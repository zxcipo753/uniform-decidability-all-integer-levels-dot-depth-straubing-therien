#!/usr/bin/env python3
"""Integer-level covering, membership, evidence checking and finite tests.

Run python3 -B verify.py for the suite. Import this file for member, coverable,
pointlike, prove, recheck, layer_bundle and witness_bound. All data are local
constants. No search needs a precomputed table or a semantic oracle.
"""
from dataclasses import dataclass, replace
from collections import deque
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, count, product
from typing import FrozenSet, Optional, Tuple
import argparse
import base64
import hashlib
import json
import random
import re
import sys
import unittest
import zlib



# Certificate syntax, transfer and proof checking (Sections 2, 3 and 10)

@dataclass(frozen=True)
class Morphism:
    mul: Tuple[Tuple[int, ...], ...]
    unit: int
    letters: Tuple[int, ...]
    alph: Tuple[int, ...]   # bit masks of alphabets

    def validate(self):
        m = len(self.mul)
        ids = range(m)
        require(m and self.unit in ids and len(self.alph) == m, "bad monoid sizes")
        require(self.alph[self.unit] == 0, "bad alphabet at the identity")
        for a, x in enumerate(self.letters):
            require(x in ids and self.alph[x] == 1 << a, "bad letter image")
        for x, row in enumerate(self.mul):
            require(len(row) == m and all(y in ids for y in row), "bad table")
            require(row[self.unit] == x and self.mul[self.unit][x] == x, "bad unit")
            for y in ids:
                require(self.alph[row[y]] == self.alph[x] | self.alph[y],
                        "alphabet is not multiplicative")
        # Check associativity on generators on the right, plus generation.
        seen = {self.unit}
        agenda = [self.unit]
        while agenda:
            x = agenda.pop()
            for a in self.letters:
                y = self.mul[x][a]
                if y not in seen:
                    seen.add(y)
                    agenda.append(y)
        require(len(seen) == m, "input monoid must be the image")
        for x in ids:
            for y in ids:
                for a in self.letters:
                    require(self.mul[self.mul[x][y]][a] == self.mul[x][self.mul[y][a]],
                            "bad multiplication")

    def multiply(self, xs):
        value = self.unit
        for x in xs:
            value = self.mul[value][x]
        return value


@dataclass(frozen=True)
class Node:
    label: int
    grades: Tuple[int, ...]
    allow: Tuple[FrozenSet[int], ...]

    @property
    def sort(self):
        return len(self.allow) - len(self.grades)

    def at(self, level):
        return self.allow[level - 1]

    def padded(self):
        return (-1,) * self.sort + self.grades


@dataclass(frozen=True)
class Row:
    node: Node
    rule: tuple  # ('atom', letter), ('weak', r), ('mul', r, s), ('ins', r, i, Z)


@dataclass(frozen=True)
class Certificate:
    states: Tuple[Node, ...]
    rows: Tuple[Row, ...]
    query: int


class Invalid(ValueError):
    """A failed check of a finite proof object."""


def require(ok, message):
    if not ok:
        raise Invalid(message)


def maxima(a, b):
    return tuple(max(x, y) for x, y in zip(a, b))


def changed(a, b):
    """Largest grade index with a change. Zero means literal equality."""
    return max((i for i, (x, y) in enumerate(zip(a, b), 1) if x != y), default=0)


def safe_at(index, inmax, outmax, change):
    """Called after including all children of index >= index.

    The grade at 'index' occurs there only at the root. Larger raw grades
    have their subtree maxima in inmax and outmax.
    """
    if change <= index and outmax[index - 1] <= inmax[index - 1]:
        return True
    return outmax[index:][::-1] < inmax[index:][::-1]


class Transfers:
    """Exact inverse image under permitted branch transfer (Section 2.2).

    For each input tree with a fixed possible start state we collect
       (vector of grade maxima, set of (output state, output maxima, change)).
    Output options refer to that same input tree. Taking a union of options
    over different trees would not check universal inclusion.
    """

    def __init__(self, n, states):
        self.n, self.states = n, states
        self.data = [set() for _ in states]
        self.groups = [[] for _ in range(n + 1)]
        for q, a in enumerate(states):
            self.groups[a.sort].append(q)
        self.next_sort = n

    def leaf(self, s):
        a = self.states[s]
        original = a.padded()
        opts = []
        for t in self.groups[a.sort]:
            b = self.states[t]
            if a.label == b.label:
                y = b.padded()
                opts.append((t, y, changed(original, y)))
        return original, frozenset(opts)

    def append(self, parent, child, k):
        x, opts = parent
        y, children = child
        new = set()
        for t, om, cm in opts:
            allowed = self.states[t].at(k)
            for u, co, cc in children:
                if u in allowed:
                    new.add((t, maxima(om, co), max(cm, cc)))
        return maxima(x, y), frozenset(new)

    def initial_summaries(self, s):
        # Add arbitrary forests of strictly higher indices in descending
        # order. Apply the local comparison before processing a lower index.
        src = self.states[s]
        results = {self.leaf(s)}
        for k in range(self.n, src.sort, -1):
            children = {opt for u in src.at(k) for opt in self.data[u]}
            todo = list(results)
            while todo:
                val = todo.pop()
                for c in children:
                    nxt = self.append(val, c, k)
                    if nxt not in results:
                        results.add(nxt)
                        todo.append(nxt)
            results = {
                (x, frozenset((t, y, z) for t, y, z in options
                              if safe_at(k, x, y, z)))
                for x, options in results
            }
        return results

    def finish(self, j):
        while self.next_sort >= j:
            k = self.next_sort
            for s in self.groups[k]:
                self.data[s] = self.initial_summaries(s)
            # Least closure for edges at the same index. A subtree already
            # obeys the recursive test on all its local higher requests.
            while True:
                more = False
                for s in self.groups[k]:
                    for u in self.states[s].at(k):
                        old = self.data[s]
                        new = {self.append(p, c, k) for p in old for c in self.data[u]}
                        if not new <= old:
                            old.update(new)
                            more = True
                if not more:
                    break
            self.next_sort -= 1

    def includes(self, j, src, dst):
        self.finish(j)
        return all(any(t in dst for t, _, _ in opts)
                   for s in src for _, opts in self.data[s])


class Checker:
    """Raises Invalid on a rejected certificate. No guessed semantic data."""

    def __init__(self, morphism, basis, level, cert):
        self.mu, self.basis, self.n = morphism, basis, level
        self.states, self.rows = cert.states, cert.rows
        self.query = cert.query
        require(basis in ("ST", "DD") and level > 0, "bad hierarchy")
        for s in self.states:
            self._node(s, False)
        for row in self.rows:
            self._node(row.node, True)
        self.transfer = Transfers(level, self.states)
        self.inclusion_cache = {}
        self.stats = {"simulations": 0, "transfers": 0, "joins": 0}

    def _language(self, states, j):
        require(isinstance(states, frozenset), "expected a finite state set")
        for q in states:
            require(type(q) is int and 0 <= q < len(self.states)
                    and self.states[q].sort == j, "bad state sort")

    def _node(self, a, root):
        require(len(a.allow) == self.n and 0 <= a.sort <= self.n
                and (a.sort == 0) == root, "malformed node")
        require(type(a.label) is int and 0 <= a.label < len(self.mu.mul),
                "invalid monoid label")
        require(all(type(x) is int and x >= 0 for x in a.grades), "invalid grade")
        for j in range(1, self.n + 1):
            require(j >= a.sort or not a.at(j), "decreasing edge")
            self._language(a.at(j), j)

    def products(self, pools):
        for ids in product(*pools):
            if all(self.states[x].grades == self.states[ids[0]].grades for x in ids[1:]):
                yield ids

    def includes(self, src, *dst):
        """L(src) subset of a synchronized product of target languages.

        For a fixed source state all its permitted children can coexist.
        Hence a finite union of alternatives covers it iff one alternative
        simulates it. If each failed, combine one witnessing child per
        alternative at that root. The same argument applies recursively.
        """
        if not src or len(dst) == 1 and src <= dst[0]:
            return True
        key = src, dst
        if key not in self.inclusion_cache:
            self.inclusion_cache[key] = self._simulate(src, dst)
        return self.inclusion_cache[key]

    def _simulate(self, src, dst):
        self.stats["simulations"] += 1
        pending, conditions = [], {}

        def alternatives(s, pools):
            a = self.states[s]
            options = set()
            for ids in self.products(pools):
                if self.states[ids[0]].grades != a.grades:
                    continue
                if self.mu.multiply(self.states[t].label for t in ids) != a.label:
                    continue
                pair = s, ids
                options.add(pair)
                if pair not in conditions:
                    conditions[pair] = []
                    pending.append(pair)
            return options

        initial = [alternatives(s, dst) for s in src]
        if not all(initial):
            return False
        while pending:
            pair = pending.pop()
            s, ids = pair
            a = self.states[s]
            for j in range(a.sort, self.n + 1):
                for u in a.at(j):
                    pools = tuple(self.states[t].at(j) for t in ids)
                    conditions[pair].append(alternatives(u, pools))
        live = set(conditions)
        while True:
            new = {p for p in live if all(not opts.isdisjoint(live)
                                          for opts in conditions[p])}
            if new == live:
                return all(not opts.isdisjoint(live) for opts in initial)
            live = new

    def transferred(self, j, src, dst):
        if self.includes(src, dst):
            return True
        self.stats["transfers"] += 1
        return self.transfer.includes(j, src, dst)

    def fits(self, src, dst, start):
        return all(self.includes(src.at(k), dst.at(k))
                   for k in range(start, self.n + 1))

    def joint(self, d, old, i):
        """One successful pair serves all forests of these fixed input roots.

        Otherwise for each possible pair take a child violating one of its
        conditions and request all of them together at their respective
        roots. Transfers are independent on the moved branches.
        """
        for row in self.rows:
            b = row.node
            if b.label != d.label or b.grades[i:] != d.grades or not self.fits(d, b, i):
                continue
            if i == 1:
                return True
            for widx in b.at(i - 1):
                self.stats["joins"] += 1
                w = self.states[widx]
                if w.label != old.label or w.grades != old.grades[i - 1:]:
                    continue
                if not self.fits(old, w, i - 1):
                    continue
                if all(self.transferred(j, old.at(j), b.at(j)) for j in range(1, i - 1)):
                    return True
        return False

    def constant(self, starts, m):
        todo = list(starts)
        visited = set(starts)
        while todo:
            q = self.states[todo.pop()]
            if q.label != m:
                return False
            for group in q.allow:
                for t in group - visited:
                    visited.add(t)
                    todo.append(t)
        return True

    def check_row(self, pos):
        row = self.rows[pos]
        a = row.node
        rule = row.rule
        require(isinstance(rule, tuple) and rule, "missing rule")
        op = rule[0]

        def old(k):
            require(type(k) is int and 0 <= k < pos, "ordinary premise is not earlier")
            return self.rows[k].node

        if op == "atom" and len(rule) == 2:
            k = rule[1]
            require(type(k) is int and -1 <= k < len(self.mu.letters), "bad atom")
            m = self.mu.unit if k == -1 else self.mu.letters[k]
            require(a.label == m, "atom has wrong label")
            for j in range(1, self.n + 1):
                if j == 1 and self.basis == "ST":
                    for d in a.at(1):
                        child = self.states[d]
                        x, y = self.mu.alph[m], self.mu.alph[child.label]
                        require(x & y == x and self.joint(child, a, 1),
                                "unjustified atom successor")
                else:
                    require(self.constant(a.at(j), m), "nonconstant atom branch")
        elif op == "weak" and len(rule) == 2:
            r = old(rule[1])
            require(a.label == r.label and a.grades[::-1] >= r.grades[::-1]
                    and self.fits(a, r, 1), "invalid weakening")
        elif op == "mul" and len(rule) == 3:
            left, right = old(rule[1]), old(rule[2])
            require(a.grades == left.grades == right.grades, "mixed grades")
            require(a.label == self.mu.mul[left.label][right.label], "wrong product")
            for j in range(1, self.n + 1):
                require(self.includes(a.at(j), left.at(j), right.at(j)),
                        "product does not cover branch language")
        elif op == "ins" and len(rule) == 4:
            r, i, z = old(rule[1]), rule[2], rule[3]
            require(type(i) is int and 1 <= i <= self.n, "bad insertion index")
            self._language(z, i)
            m = r.label
            require(self.mu.mul[m][m] == m == a.label, "bad idempotent label")
            require(a.grades[i:] == r.grades[i:] and a.grades[i - 1] > r.grades[i - 1],
                    "insertion fails to advance grade")
            for j in range(1, self.n + 1):
                l = r.at(j)
                require(self.includes(l, l, l), "old branches do not split over powers")
                if j == i:
                    require(self.includes(a.at(j), l, z, l), "unjustified inserted branch")
                else:
                    require(self.includes(a.at(j), l), "unjustified inherited branch")
            for d in z:
                child = self.states[d]
                if i == 1 and self.basis == "DD":
                    require(bool(self.mu.alph[m]) == bool(self.mu.alph[child.label]),
                            "bottom base mismatch")
                require(self.joint(child, r, i), "joint side condition failed")
        else:
            raise Invalid("unknown or malformed rule")

    def all_paths(self, initial, labels):
        """Universality on paths over the required set, by subset construction."""
        labels = tuple(labels)
        seen = {initial}
        todo = [initial]
        while todo:
            qs = todo.pop()
            for a in labels:
                choices = [self.states[q] for q in qs if self.states[q].label == a]
                if not choices:
                    return False
                more = frozenset(t for c in choices for t in c.at(self.n))
                if more not in seen:
                    seen.add(more)
                    todo.append(more)
        return True

    def check(self, labels):
        labels = tuple(labels)
        require(labels and all(type(x) is int and 0 <= x < len(self.mu.mul) for x in labels),
                "bad target set")
        require(type(self.query) is int and 0 <= self.query < len(self.rows), "no query row")
        for i in range(len(self.rows)):
            try:
                self.check_row(i)
            except Invalid as exc:
                raise Invalid("row {}: {}".format(i, exc)) from exc
        require(self.all_paths(self.rows[self.query].node.at(self.n), labels),
                "query misses a finite path")
        return True


def check(morphism, basis, level, cert, labels):
    morphism.validate()
    return Checker(morphism, basis, level, cert).check(frozenset(labels))


# Finite proof enumeration and constructors

def representatives(mu):
    """Breadth first words, in increasing length, for an image monoid."""
    words = {mu.unit: ()}
    queue = [mu.unit]
    for x in queue:
        for a, y in enumerate(mu.letters):
            z = mu.mul[x][y]
            if z not in words:
                words[z] = words[x] + (a,)
                queue.append(z)
    return words


def subgroup_containing(mu, labels):
    """Return a group in the input monoid containing the query if one exists."""
    def mul(x, y):
        return mu.mul[x][y]

    a = next(iter(labels))
    # In the cyclic semigroup generated by a there is a unique idempotent.
    e = a
    while mul(e, e) != e:
        e = mul(e, a)
    local = [x for x in range(len(mu.mul)) if mul(x, e) == x == mul(e, x)]
    group = {x for x in local if any(mul(x, y) == e == mul(y, x) for y in local)}
    if labels <= group:
        return e, frozenset(group)
    return None


def elementary_proof(mu, n, labels):
    """Construct a list for a singleton or a subset of a finite subgroup.

    Uses insertions of every index up to n. The decision routine checks
    this proof with the same verifier as all other proposals.
    """
    if len(labels) == 1:
        e = next(iter(labels))
        group = frozenset({e})
    else:
        info = subgroup_containing(mu, labels)
        if info is None:
            return None
        e, group = info

    words = representatives(mu)
    needed = set()
    for p in group:
        x = mu.unit
        needed.add(x)
        for a in words[p]:
            needed.add(mu.letters[a])
            x = mu.mul[x][mu.letters[a]]
            needed.add(x)

    def grades(j, t):
        return tuple(int(k <= t) for k in range(j + 1, n + 1))

    empty = frozenset()
    # kind 0 is a constant-label tree, kind 1 allows all group labels.
    keys = [(kind, p, j, t)
            for kind, domain in [(0, sorted(needed)), (1, sorted(group))]
            for p in domain for j in range(1, n + 1) for t in range(j, n + 1)]
    ids = {key: i for i, key in enumerate(keys)}
    const = {(p, j): frozenset(ids[0, p, j, t] for t in range(j, n + 1))
             for p in needed for j in range(1, n + 1)}
    full = {j: frozenset(ids[1, p, j, t] for p in group for t in range(j, n + 1))
            for j in range(1, n + 1)}

    def node(kind, p, j, t):
        return Node(p, grades(j, t),
                    tuple(empty if k < j else
                          full[k] if kind and k <= t else const[p, k]
                          for k in range(1, n + 1)))

    states = tuple(node(*key) for key in keys)
    rows = []
    initial = {}

    def add(a, rule):
        rows.append(Row(a, rule))
        return len(rows) - 1

    for p, word in words.items():
        if p not in needed:
            continue
        if len(word) <= 1:
            rule = ("atom", word[0] if word else -1)
        else:
            prev = mu.multiply(mu.letters[a] for a in word[:-1])
            rule = ("mul", initial[prev, 0], initial[mu.letters[word[-1]], 0])
        initial[p, 0] = add(node(0, p, 0, 0), rule)
        # Also provide the root extensions needed by the ST atom rule.
        for t in range(1, n + 1):
            initial[p, t] = add(node(0, p, 0, t), ("weak", initial[p, 0]))

    head = initial[e, 0]
    if len(group) > 1:
        for t in range(1, n + 1):
            head = add(node(1, e, 0, t), ("ins", head, t, full[t]))
            for p in sorted(group - {e}):
                add(node(1, p, 0, t), ("mul", head, initial[p, t]))
    return Certificate(states, tuple(rows), head)


def _choices(ids, bits):
    return frozenset(x for i, x in enumerate(ids) if (bits >> i) & 1)


class GridCodes:
    """Mixed-radix bijection for a fixed list of grammar sorts and dimensions.

    This is an encoding of Chapter 2 certificates, independent of the
    semantic grids used in the existence proof.
    """

    def __init__(self, mu, n, sorts, rows, grade):
        self.mu, self.n, self.sorts, self.rows, self.grade = mu, n, sorts, rows, grade
        self.pools = [tuple(i for i, s in enumerate(sorts) if s == j)
                      for j in range(n + 1)]
        self.sizes = [1 << len(pool) for pool in self.pools]
        self.node_counts = [len(mu.mul) * (grade + 1) ** (n - j)
                            * (1 << sum(len(p) for p in self.pools[j:]))
                            for j in range(n + 1)]
        self.rule_counts = [1 + len(mu.letters) + p + p * p + p * sum(self.sizes[1:])
                            for p in range(rows)]
        self.count = rows
        for s in sorts:
            self.count *= self.node_counts[s]
        for r in self.rule_counts:
            self.count *= self.node_counts[0] * r

    def node(self, s, code):
        code, label = divmod(code, len(self.mu.mul))
        h = []
        for _ in range(self.n - s):
            code, t = divmod(code, self.grade + 1)
            h.append(t)
        allow = []
        for k in range(1, self.n + 1):
            if k < s:
                allow.append(frozenset())
            else:
                code, bits = divmod(code, self.sizes[k])
                allow.append(_choices(self.pools[k], bits))
        return Node(label, tuple(h), tuple(allow))

    def rule(self, p, code):
        if code < 1 + len(self.mu.letters):
            return "atom", code - 1
        code -= 1 + len(self.mu.letters)
        if code < p:
            return "weak", code
        code -= p
        if code < p * p:
            return "mul", code // p, code % p
        code -= p * p
        code, old = divmod(code, p)
        for k in range(1, self.n + 1):
            if code < self.sizes[k]:
                return "ins", old, k, _choices(self.pools[k], code)
            code -= self.sizes[k]
        raise ArithmeticError("out of range rule code")

    def decode(self, code):
        if not 0 <= code < self.count:
            raise ValueError("out of range certificate code")
        code, query = divmod(code, self.rows)
        states, rows = [], []
        for j in self.sorts:
            code, x = divmod(code, self.node_counts[j])
            states.append(self.node(j, x))
        for i, r in enumerate(self.rule_counts):
            code, x = divmod(code, self.node_counts[0])
            code, y = divmod(code, r)
            rows.append(Row(self.node(0, x), self.rule(i, y)))
        return Certificate(tuple(states), tuple(rows), query)


def certificates(mu, n):
    """Exhaust all finite proof objects, in finite batches of increasing size."""
    for bound in count(2):
        for s in range(1, bound):
            for r in range(1, bound - s + 1):
                g = bound - s - r
                for sorts in product(range(1, n + 1), repeat=s):
                    if n not in sorts:    # the query requires a nonempty path
                        continue
                    codes = GridCodes(mu, n, sorts, r, g)
                    for number in range(codes.count):
                        yield codes.decode(number)



def scattered_proof(mu, labels):
    """Extra short ST level-one proofs, validated by the ordinary checker.

    For each nonempty alphabet B, let S contain all p e q over B with
    e idempotent of alphabet B. Then S is contained in S*S by splitting
    at e. Each letter in B can grant S as its full path language, with
    cyclic side tests discharged by the ordinary word products for S.
    The routine also tries products of all these sets and singletons.
    """
    rows, states, paths, first = [], [], {}, {}
    words = representatives(mu)

    def path(s):
        if s not in paths:
            qs = frozenset(range(len(states), len(states) + len(s)))
            paths[s] = (qs,)
            states.extend(Node(x, (), (qs,)) for x in sorted(s))
        return paths[s]

    def add(label, branch, rule):
        pos = len(rows)
        rows.append(Row(Node(label, (0,), path(branch)), rule))
        first.setdefault(branch, pos)
        return pos

    def done():
        for s, q in first.items():
            if labels <= s:
                return Certificate(tuple(states), tuple(rows), q)
        return None

    singles = {}
    for p, word in words.items():
        if len(word) <= 1:
            rule = ("atom", word[0] if word else -1)
        else:
            prev = mu.multiply(mu.letters[a] for a in word[:-1])
            rule = ("mul", singles[prev], singles[mu.letters[word[-1]]])
        singles[p] = add(p, frozenset({p}), rule)

    for mask in sorted(set(mu.alph) - {0}):
        local = [x for x in words if mu.alph[x] & mask == mu.alph[x]]
        anchors = [x for x in local if mu.alph[x] == mask and mu.mul[x][x] == x]
        s = frozenset(mu.mul[mu.mul[x][e]][y] for x in local for e in anchors for y in local)
        if not s or s in first:
            continue
        ids = {}
        for x in local:
            w = words[x]
            if not w:
                continue
            if len(w) == 1:
                rule = ("atom", w[0])
            else:
                prev = mu.multiply(mu.letters[a] for a in w[:-1])
                rule = ("mul", ids[prev], ids[mu.letters[w[-1]]])
            ids[x] = add(x, s, rule)
        result = done()
        if result:
            return result

    alphabet = list(first)
    todo = list(first)
    for s in todo:
        for t in alphabet:
            new = frozenset(mu.mul[x][y] for x in s for y in t)
            if new in first:
                continue
            left, right = first[s], first[t]
            add(mu.mul[rows[left].node.label][rows[right].node.label],
                new, ("mul", left, right))
            todo.append(new)
            if labels <= new:
                return done()
    return done()



def context_proof(mu, n, labels):
    """Recognize a subset of x H y for a subgroup H and fixed contexts x,y.

    Combine ordinary elementary lists by disjoint union, grade promotion
    and products. There is no additional rule in the checker.
    """
    m = len(mu.mul)
    tried = set()
    for a in range(m):
        info = subgroup_containing(mu, frozenset({a}))
        if not info or info[1] in tried or len(info[1]) <= 1:
            continue
        h = info[1]
        tried.add(h)
        for x in range(m):
            left = {mu.mul[x][s] for s in h}
            if len(left) < len(labels):
                continue
            for y in range(m):
                total = {mu.mul[z][y] for z in left}
                if labels <= total:
                    factors = []
                    if x != mu.unit:
                        factors.append(frozenset({x}))
                    factors.append(h)
                    if y != mu.unit:
                        factors.append(frozenset({y}))
                    return _combine(mu, n, factors)
    return None


def _combine(mu, n, sets):
    """Join elementary lists. Each final row allows all n-trees on its set."""
    states, rows = [], []
    top = None
    goal = None
    vector = (1,) * n

    for labels in sets:
        part = elementary_proof(mu, n, labels)
        offset, base = len(states), len(rows)

        def shift(qs):
            return frozenset(q + offset for q in qs)

        def node(a):
            return Node(a.label, a.grades, tuple(shift(x) for x in a.allow))

        def rule(old):
            op = old[0]
            if op == "atom":
                return old
            if op == "ins":
                return op, base + old[1], old[2], shift(old[3])
            if op in ("mul", "weak"):
                return (op,) + tuple(x + base for x in old[1:])
            raise ValueError("bad elementary rule")

        states.extend(node(a) for a in part.states)
        rows.extend(Row(node(a.node), rule(a.rule)) for a in part.rows)
        head = base + part.query
        if rows[head].node.grades != vector:
            a = rows[head].node
            rows.append(Row(Node(a.label, vector, a.allow), ("weak", head)))
            head = len(rows) - 1
        if top is None:
            top, goal = head, labels
            continue
        goal = frozenset(mu.mul[x][y] for x in goal for y in labels)
        options = frozenset(range(len(states), len(states) + len(goal)))
        allow = (frozenset(),) * (n - 1) + (options,)
        states.extend(Node(x, (), allow) for x in sorted(goal))
        label = mu.mul[rows[top].node.label][rows[head].node.label]
        rows.append(Row(Node(label, vector, allow), ("mul", top, head)))
        top = len(rows) - 1
    return Certificate(tuple(states), tuple(rows), top)


# Finite automata, signatures and the interleaved decision procedure

#!/usr/bin/env python3



@dataclass(frozen=True)
class DFA:
    transitions: Tuple[Tuple[int, ...], ...]
    start: int
    final: FrozenSet[int]

    @classmethod
    def from_dict(cls, d):
        return cls(tuple(tuple(r) for r in d["transitions"]), d["start"], frozenset(d["final"]))

    def validate(self):
        q = len(self.transitions)
        require(q and self.start in range(q) and self.final <= set(range(q)), "bad DFA")
        k = len(self.transitions[0])
        for row in self.transitions:
            require(len(row) == k and all(x in range(q) for x in row), "bad transition")
        return k


def _compose(left, right):
    return (tuple(tuple(g[x] for x in f) for f, g in zip(left[0], right[0])),
            left[1] | right[1])


class _ActionRow:
    """One row of the action table, computed as entries are read."""
    def __init__(self, image, i):
        self.image, self.i = image, i

    def __len__(self):
        return len(self.image.actions)

    def __getitem__(self, j):
        return self.image.product(self.i, j)


class ActionImage:
    """A transformation monoid represented without a quadratic table.

    Every multiplication is simultaneous function composition and union
    of the masks. The constructor is used only for DFA input.
    """
    def __init__(self, actions, letters):
        self.actions = tuple(actions)
        self.index = {x: i for i, x in enumerate(self.actions)}
        self.unit = 0
        self.alph = tuple(x[1] for x in self.actions)
        self.letters = letters
        self.mul = tuple(_ActionRow(self, i) for i in range(len(actions)))

    def product(self, x, y):
        return self.index[_compose(self.actions[x], self.actions[y])]

    def multiply(self, xs):
        value = self.unit
        for x in xs:
            value = self.product(value, x)
        return value

    def validate(self):
        # Associativity and both identity laws hold for actions of these
        # dimensions. Closure under the generators and reachability imply
        # closure under every action.
        shapes = tuple(len(t) for t in self.actions[self.unit][0])
        require(self.actions[self.unit] == (tuple(tuple(range(n)) for n in shapes), 0),
                "bad identity action")
        require(self.alph == tuple(x[1] for x in self.actions)
                and len(self.index) == len(self.actions)
                and all(self.index[x] == i for i, x in enumerate(self.actions)),
                "bad action index")
        for k, i in enumerate(self.letters):
            maps, mask = self.actions[i]
            require(mask == 1 << k and len(maps) == len(shapes)
                    and all(len(f) == n and all(x in range(n) for x in f)
                            for f, n in zip(maps, shapes)), "bad generator action")
        todo = [self.unit]
        seen = {self.unit}
        for x in todo:
            for i in self.letters:
                y = self.product(x, i)
                if y not in seen:
                    todo.append(y)
                    seen.add(y)
        require(len(seen) == len(self.actions), "unreachable action")


def recognize(dfas, compressed=None):
    """Image monoid of the joint right action, including the letter-set mask.

    Returns the morphism and the accepting subset of labels for each DFA.
    """
    require(dfas, "need at least one automaton")
    k = dfas[0].validate()
    require(all(d.validate() == k for d in dfas), "alphabet sizes differ")
    identity = (tuple(tuple(range(len(d.transitions))) for d in dfas), 0)
    generators = [
        (tuple(tuple(row[a] for row in d.transitions) for d in dfas), 1 << a)
        for a in range(k)
    ]

    elements, index = [identity], {identity: 0}
    for x in elements:
        for a in generators:
            p = _compose(x, a)
            if p not in index:
                index[p] = len(elements)
                elements.append(p)
    letters = tuple(index[y] for y in generators)
    if compressed is None:
        compressed = len(elements) > 128
    if compressed:
        mu = ActionImage(elements, letters)
    else:
        mul = tuple(tuple(index[_compose(x, y)] for y in elements) for x in elements)
        mu = Morphism(mul, 0, letters, tuple(x[1] for x in elements))
    regions = tuple(frozenset(s for s, (maps, _) in enumerate(elements)
                              if maps[i][d.start] in d.final) for i, d in enumerate(dfas))
    return mu, regions


class Tests:
    """Interned signatures of all marked products with at most r markers
    per level, starting with the base. Signatures at positive levels consist
    of sets of tuples of lower state IDs alternating with marker indices.
    """
    def __init__(self, basis, n, r):
        require(basis in ("ST", "DD") and n >= 0 and r >= 0, "bad bounds")
        self.basis, self.n, self.r = basis, n, r
        initial = (frozenset({(0,)}),) + (frozenset(),) * r
        self.pool = [None] + [[initial] for _ in range(n)]
        self.ids = [None] + [{initial: 0} for _ in range(n)]
        self.delta = [{} for _ in range(n + 1)]

    def read(self, state, letter):
        # Dependency stack avoids recursion in the input level.
        stack = [(self.n, state)]
        while stack:
            i, q = stack[-1]
            key = q, letter
            if key in self.delta[i]:
                stack.pop()
                continue
            if i == 0:
                self.delta[0][key] = int(self.basis == "DD")
                stack.pop()
                continue
            old = self.pool[i][q]
            lower = self.delta[i - 1]
            missing = {t[-1] for group in old for t in group if (t[-1], letter) not in lower}
            if missing:
                stack.extend((i - 1, m) for m in missing)
                continue
            new = []
            for ell, group in enumerate(old):
                endings = {t[:-1] + (lower[t[-1], letter],) for t in group}
                if ell:
                    endings.update(t + (letter, 0) for t in old[ell - 1])
                new.append(frozenset(endings))
            signature = tuple(new)
            if signature not in self.ids[i]:
                self.ids[i][signature] = len(self.pool[i])
                self.pool[i].append(signature)
            self.delta[i][key] = self.ids[i][signature]
            stack.pop()
        return self.delta[self.n][state, letter]

    def state(self, word):
        q = 0
        for a in word:
            q = self.read(q, a)
        return q


def _freeze_labels(mu, labels):
    """Materialize and validate a nonempty target set of in-range labels."""
    if isinstance(labels, (str, bytes)):
        raise TypeError("labels must be an iterable of integer monoid elements")
    frozen = frozenset(labels)
    if not frozen:
        raise ValueError("labels must be nonempty")
    size = len(mu.mul)
    for m in frozen:
        if isinstance(m, bool) or not isinstance(m, int) or m < 0 or m >= size:
            raise ValueError("label out of range: {!r}".format(m))
    return frozen


def finite_steps(mu, basis, n, r, labels):
    """Yield work units, then return True iff this rank has no common cell."""
    target = _freeze_labels(mu, labels)
    tests = Tests(basis, n, r)
    start = mu.unit, 0
    todo, seen = deque([start]), {start}
    contents = {}
    while todo:
        m, q = todo.popleft()
        if m in target:
            cell = contents.setdefault(q, set())
            cell.add(m)
            if target <= cell:
                return False
        for a, u in enumerate(mu.letters):
            nxt = mu.mul[m][u], tests.read(q, a)
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
        yield None
    return True


def separated(mu, basis, n, r, labels):
    """An obstruction at rank r. Failure to find one here is inconclusive."""
    target = _freeze_labels(mu, labels)
    gen = finite_steps(mu, basis, n, r, target)
    while True:
        try:
            next(gen)
        except StopIteration as answer:
            return answer.value


def negative(mu, basis, n, labels):
    # Lower levels are contained in the requested level. Search by the
    # sum of depth and marker bound so a small obstruction stays small.
    # Visit every positive bound at depth n eventually.
    target = _freeze_labels(mu, labels)
    for size in count(2):
        for depth in range(1, min(size, n + 1)):
            r = size - depth
            if (yield from finite_steps(mu, basis, depth, r, target)):
                return depth, r
            yield None


@dataclass(frozen=True)
class Answer:
    pointlike: bool
    rank: Optional[int] = None
    depth: Optional[int] = None
    proof: Optional[Certificate] = None


def check_answer(mu, basis, n, labels, answer):
    """Recheck the finite data returned by pointlike()."""
    labels = frozenset(labels)
    validate_problem(mu, basis, n, labels)
    if n == 0:
        return answer.pointlike == (basis == "ST" or len({bool(mu.alph[x]) for x in labels}) == 1)
    if answer.pointlike:
        return answer.proof is not None and Checker(mu, basis, n, answer.proof).check(labels)
    return (answer.rank is not None and answer.depth is not None
            and 1 <= answer.depth <= n
            and separated(mu, basis, answer.depth, answer.rank, labels))


def validate_problem(mu, basis, n, labels):
    mu.validate()
    require(basis in ("ST", "DD") and type(n) is int and n >= 0, "bad level")
    require(labels and labels <= set(range(len(mu.mul))), "invalid target set")


def pointlike(mu, basis, n, labels, proposal=None):
    """Decide a single nonempty set. Keep a certificate or the separating rank."""
    labels = frozenset(labels)
    validate_problem(mu, basis, n, labels)
    if n == 0:
        return Answer(basis == "ST" or len({bool(mu.alph[x]) for x in labels}) == 1)

    def checked(c):
        Checker(mu, basis, n, c).check(labels)
        return Answer(True, proof=c)

    if proposal is not None:
        return checked(proposal)
    if len({mu.alph[x] for x in labels}) > 1:
        # Existence of each individual letter is already a one-marker test.
        return Answer(False, rank=1, depth=1)
    proof = elementary_proof(mu, n, labels)
    if proof is not None:
        return checked(proof)

    # Give simple obstructions a head start. Continue the same generator.
    neg = negative(mu, basis, n, labels)
    for _ in range(256):
        try:
            next(neg)
        except StopIteration as end:
            return Answer(False, depth=end.value[0], rank=end.value[1])

    proof = context_proof(mu, n, labels)
    if proof is not None:
        return checked(proof)
    if n == 1 and basis == "ST":
        proof = scattered_proof(mu, labels)
        if proof is not None:
            return checked(proof)

    for cert in certificates(mu, n):
        try:
            return checked(cert)
        except Invalid:
            pass
        try:
            next(neg)
        except StopIteration as end:
            return Answer(False, depth=end.value[0], rank=end.value[1])


def _cover_regions(mu, basis, n, k, regions):
    require(basis in ("ST", "DD") and type(n) is int and n >= 0, "bad hierarchy")
    if not k or any(not s for s in regions):
        return True
    if not regions or k.intersection(*regions):
        return False
    checked = set()
    for choice in product(k, *regions):
        labels = frozenset(choice)
        if labels in checked:
            continue
        checked.add(labels)
        if n and len({mu.alph[m] for m in labels}) > 1:
            continue
        if pointlike(mu, basis, n, labels).pointlike:
            return False
    return True


def coverable(basis, n, language, against):
    mu, regions = recognize([language] + list(against))
    return _cover_regions(mu, basis, n, regions[0], regions[1:])


def member(basis, n, language):
    mu, (k,) = recognize([language])
    return _cover_regions(mu, basis, n, k, (frozenset(range(len(mu.mul))) - k,))


def solve(d):
    basis, n = d["basis"], d["level"]
    language = DFA.from_dict(d["language"])
    if "against" in d:
        return {"coverable": coverable(basis, n, language,
                                       [DFA.from_dict(x) for x in d["against"]])}
    return {"member": member(basis, n, language)}


# Aperiodic examples (Appendix D)

#!/usr/bin/env python3



def layers(n):
    """On letters a,c,d_1,...,d_(n-1),A,B, the first hit decides A or B."""
    require(n >= 1, "a positive level is needed")
    rows = []
    for q in range(n + 3):
        if q > n:                             # two absorbing outcomes
            rows.append((q,) * (n + 3))
            continue
        row = [q if q > 1 else 1, q]          # letters a and c
        for k in range(1, n):
            if q > k:
                row.append(q)
            else:
                hit = (q == 1 if k == 1 else q != k)
                row.append(k + 1 if hit else 0)
        hit = (q == 1 if n == 1 else q != n)
        row += [n + 1 if hit else 0, n + 2 if hit else 0]
        rows.append(tuple(row))
    return DFA(tuple(rows), 0, frozenset({n + 1}))


class Builder:
    """Build an ordinary finite list. All nested grade tags are zero."""
    def __init__(self, mu, n):
        self.mu, self.n = mu, n
        self.rows, self.states = [], []
        self.atoms, self.products, self.const = {}, {}, {}
        self.empty = frozenset()
        self.zero = (0,) * n

    def add(self, node, rule):
        self.rows.append(Row(node, rule))
        return len(self.rows) - 1

    def node(self, r):
        return self.rows[r].node

    def label(self, r):
        return self.node(r).label

    def constants(self, m):
        if m not in self.const:
            first = len(self.states)
            lang = tuple(frozenset({first + k}) for k in range(self.n))
            self.const[m] = lang
            for j in range(1, self.n + 1):
                edges = (self.empty,) * (j - 1) + lang[j - 1:]
                self.states.append(Node(m, (0,) * (self.n - j), edges))
        return self.const[m]

    def grade(self, j):
        return tuple(int(k == j) for k in range(1, self.n + 1))

    def atom(self, k):
        if k not in self.atoms:
            m = self.mu.letters[k]
            self.atoms[k] = self.add(Node(m, self.zero, self.constants(m)), ("atom", k))
        return self.atoms[k]

    def multiply(self, *args):
        """Multiply rows with all the constant branches at their own label."""
        r = args[0]
        for t in args[1:]:
            if (r, t) not in self.products:
                m = self.mu.mul[self.label(r)][self.label(t)]
                node = Node(m, self.zero, self.constants(m))
                self.products[r, t] = self.add(node, ("mul", r, t))
            r = self.products[r, t]
        return r

    def stabilize(self, p):
        r = p
        for _ in range(len(self.mu.mul)):
            if self.mu.mul[self.label(r)][self.label(p)] == self.label(r):
                return r
            r = self.multiply(r, p)
        raise ValueError("expected an aperiodic action")

    def pair_node(self, j, a, b):
        """A at the root and on strictly higher forests, B on the j-forest."""
        edges = (self.empty,) * (j - 1) + (self.constants(b)[j - 1],)
        return Node(a, self.grade(j), edges + self.constants(a)[j:])

    def diagonal(self, j, p):
        a = self.label(p)
        return self.add(self.pair_node(j, a, a), ("weak", p))

    def pair_product(self, j, *args):
        r = args[0]
        for t in args[1:]:
            a = self.mu.mul[self.label(r)][self.label(t)]
            left = next(iter(self.node(r).at(j)))
            right = next(iter(self.node(t).at(j)))
            b = self.mu.mul[self.states[left].label][self.states[right].label]
            r = self.add(self.pair_node(j, a, b), ("mul", r, t))
        return r

    def old(self, j, p):
        """Keep constant forests of indices at least j."""
        edges = (self.empty,) * (j - 1) + self.node(p).allow[j - 1:]
        return self.add(replace(self.node(p), allow=edges), ("weak", p))

    def build(self):
        # For j from 1 to n-1 build a pair U_j -> V_j at j.
        # In the first step U_0 and V_0 only need base agreement.
        u, v, pair = self.atom(0), self.atom(1), None
        for j in range(1, self.n):
            d = self.atom(j + 1)
            z = self.stabilize(self.multiply(v, d))
            x = self.multiply(z, u, d)
            if j > 1:
                # This very row witnesses the lower comparison in the join.
                self.pair_product(j - 1, self.diagonal(j - 1, z), pair,
                                  self.diagonal(j - 1, d))
            u, v = z, self.multiply(z, x, z)
            old = self.old(j, z)
            middle = self.node(x).at(j)
            pair = self.add(self.pair_node(j, self.label(u), self.label(v)),
                            ("ins", old, j, middle))

        # Two top outcomes. Both labels fix their own result on the right.
        a, b = self.atom(self.n + 1), self.atom(self.n + 2)
        e = self.stabilize(self.multiply(v, a, v, b))
        support = {}
        for d in (a, b):
            s = self.label(self.multiply(e, u, d, e))
            if self.n == 1:
                root = self.multiply(e, u, d, e)
            else:
                k = self.n - 1
                diag = self.diagonal(k, e)
                root = self.pair_product(k, diag, pair, self.diagonal(k, d), diag)
            require(self.label(root) == s, "wrong top event")
            support[s] = root
        labels = frozenset(support)
        require(len(labels) == 2, "events are not distinct")
        unit = self.label(e)
        for s in labels:
            require(self.mu.mul[s][unit] == s == self.mu.mul[unit][s]
                    and all(self.mu.mul[s][t] == s for t in labels), "bad event action")

        # One cyclic rule at n. An n-branch can be any tree on the two labels.
        old = self.old(max(1, self.n - 1), e)
        full = frozenset(range(len(self.states), len(self.states) + len(labels)))
        forest = (self.empty,) * (self.n - 1) + (full,)
        self.states.extend(Node(s, (), forest) for s in sorted(labels))
        new = Node(unit, self.grade(self.n), self.node(old).allow[:-1] + (full,))
        query = self.add(new, ("ins", old, self.n, full))
        for s, root in support.items():
            raised = self.add(replace(self.node(root), grades=new.grades), ("weak", root))
            self.add(replace(new, label=s), ("mul", query, raised))

        return Certificate(tuple(self.states), tuple(self.rows), query), labels


def instance(n):
    dfa = layers(n)
    mu, (final,) = recognize([dfa], compressed=True)
    cert, labels = Builder(mu, n).build()
    require(len(labels & final) == 1, "event labels do not separate acceptance")
    return mu, cert, labels


def run(n):
    mu, cert, labels = instance(n)
    require({r.rule[2] for r in cert.rows if r.rule[0] == "ins"}
            == set(range(1, n + 1)), "missing level")
    for basis in ("ST", "DD"):
        answer = pointlike(mu, basis, n, labels, proposal=cert)
        require(answer.pointlike and check_answer(mu, basis, n, labels, answer),
                "recheck failed")
    checker = Checker(mu, "DD", n, cert)
    checker.check(labels)
    return dict(level_tested=n, alphabet=n + 3, dfa_states=n + 3,
                image=len(mu.mul), labels=sorted(labels), grammar_states=len(cert.states),
                rows=len(cert.rows), insertion_indices=list(range(1, n + 1)),
                joins_checked=checker.stats["joins"], ST_member=False, DD_member=False)


# Serialization and checking of whole-instance evidence

#!/usr/bin/env python3



def encode(cert):
    def node(x):
        return [x.label, list(x.grades), [sorted(s) for s in x.allow]]

    def rule(r):
        return [*r[:3], sorted(r[3])] if r[0] == "ins" else list(r)

    return dict(states=[node(x) for x in cert.states],
                rows=[[node(row.node), rule(row.rule)] for row in cert.rows],
                query=cert.query)


def decode(raw):
    def node(x):
        m, h, allow = x
        return Node(m, tuple(h), tuple(frozenset(a) for a in allow))

    def rule(r):
        if r[0] == "ins":
            require(len(r) == 4, "bad insertion fields")
            return r[0], r[1], r[2], frozenset(r[3])
        return tuple(r)

    return Certificate(tuple(node(x) for x in raw["states"]),
                       tuple(Row(node(x), rule(r)) for x, r in raw["rows"]),
                       raw["query"])


def setup(problem):
    base, n = problem["basis"], problem["level"]
    require(base in ("ST", "DD") and type(n) is int and n >= 0, "invalid hierarchy")
    inputs = [DFA.from_dict(problem["language"])]
    if "against" in problem:
        inputs.extend(DFA.from_dict(d) for d in problem["against"])
        mu, regions = recognize(inputs)
        key = "coverable"
    else:
        mu, (k,) = recognize(inputs)
        regions = k, frozenset(range(len(mu.mul))) - k
        key = "member"
    mu.validate()
    return base, n, mu, regions, key


def choices(regions):
    seen = set()
    for choice in product(*regions):
        labels = frozenset(choice)
        if labels not in seen:
            seen.add(labels)
            yield labels


def counterexample(problem, key, labels, proof):
    out = dict(problem=problem, result={key: False}, labels=sorted(labels))
    if proof is not None:
        out["proof"] = encode(proof)
    return out


def prove(problem):
    """Produce either a pointlike obstruction or a finite menu of signatures."""
    base, n, mu, regions, key = setup(problem)
    ranks = set()
    for labels in choices(regions):
        if len(labels) == 1:
            return counterexample(problem, key, labels, None)
        ans = pointlike(mu, base, n, labels)
        if ans.pointlike:
            return counterexample(problem, key, labels, ans.proof)
        ranks.add((ans.depth or 0, ans.rank or 0))
    return dict(problem=problem, result={key: True}, tests=[list(x) for x in sorted(ranks)])


def recheck(bundle):
    base, n, mu, regions, key = setup(bundle["problem"])
    result = bundle["result"]
    require(set(result) == {key} and type(result[key]) is bool, "wrong type of verdict")
    if result[key]:
        tests = bundle["tests"]
        require(type(tests) is list, "expected a menu of signatures")
        for d, r in tests:
            require(type(d) is int and 0 <= d <= n and type(r) is int and r >= 0,
                    "out of range test")
        for labels in choices(regions):
            require(any(separated(mu, base, d, r, labels) for d, r in tests),
                    "some choice is not excluded by the tests")
    else:
        labels = frozenset(bundle["labels"])
        require(labels and all(type(x) is int and 0 <= x < len(mu.mul) for x in labels),
                "bad obstruction labels")
        require(all(labels & s for s in regions), "obstruction misses a language")
        if n == 0:
            require(base == "ST" or len({bool(mu.alph[x]) for x in labels}) == 1,
                    "base separates labels")
        elif len(labels) > 1 or "proof" in bundle:
            require("proof" in bundle, "missing positive certificate")
            Checker(mu, base, n, decode(bundle["proof"])).check(labels)
    return result


def layer_bundle(n, base):
    d = layers(n)
    problem = dict(basis=base, level=n,
                   language=dict(transitions=[list(x) for x in d.transitions],
                                 start=d.start, final=sorted(d.final)))
    _, cert, labels = instance(n)
    return counterexample(problem, "member", labels, cert)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    ops = cli.add_subparsers(dest="op", required=True)
    for op in ("prove", "check"):
        cmd = ops.add_parser(op)
        cmd.add_argument("file", type=argparse.FileType("r", encoding="utf-8"),
                         help="JSON file, or - for standard input")
    cmd = ops.add_parser("layers")
    cmd.add_argument("level", type=int)
    cmd.add_argument("base", choices=("ST", "DD"))
    args = cli.parse_args()
    if args.op == "check":
        result = recheck(json.load(args.file))
        print(json.dumps(dict(verified=True, result=result)))
        return
    if args.op == "prove":
        bundle = prove(json.load(args.file))
    else:
        bundle = layer_bundle(args.level, args.base)
    recheck(bundle)
    print(json.dumps(bundle, separators=(",", ":")))


# Exhaustion of finite images and witness bounds

#!/usr/bin/env python3



def monoids(alphabet, size):
    """Generated morphisms with tracked letter sets, up to renumbering.

    Fix 0 as identity. Number the letter images 1 through a (all distinct
    because they have different alphabets). Enumerate their right actions
    on all nonidentity elements and retain consistent reachable actions
    with the first-discovery numbering. Right multiplication by a word
    depends only on its value at 0 in the regular action of a monoid.
    """
    a, m = alphabet, size
    if m < 1 or a < 0 or a >= m or (1 << a) > m:
        return
    if a == 0 and m != 1:
        return
    # Build one row at a time in order of first discovery. A destination
    # must have the forced mask, or be exactly the next undiscovered ID.
    pending = [((tuple(range(1, a + 1)),), (0,) + tuple(1 << i for i in range(a)))]
    while pending:
        table, masks = pending.pop()
        x = len(table)
        if x < m:
            if x >= len(masks):
                continue  # no unprocessed reachable state
            partials = [((), masks)]
            for letter in range(a):
                want = masks[x] | (1 << letter)
                extended = []
                for row, seen in partials:
                    for y, v in enumerate(seen):
                        if v == want:
                            extended.append((row + (y,), seen))
                    if len(seen) < m:
                        nxt = seen + (want,)
                        if len(nxt) + (1 << a) - len(set(nxt)) <= m:
                            extended.append((row + (len(seen),), nxt))
                partials = extended
            pending.extend((table + (row,), discovered) for row, discovered in partials)
            continue

        acts = [tuple(range(m))]
        good = True
        for x, f in enumerate(acts):
            for letter in range(a):
                g = tuple(table[t][letter] for t in f)
                y = table[x][letter]
                if y == len(acts):
                    acts.append(g)
                elif y > len(acts) or acts[y] != g:
                    good = False
                    break
            if not good:
                break
        if good and len(acts) == m:
            mu = Morphism(tuple(zip(*acts)), 0, tuple(range(1, a + 1)), masks)
            mu.validate()
            yield mu


def witness_bound(n, a, m):
    """A common upper bound, with no claim of minimality.

    Run the two-search program per instance, recheck evidence, and bound
    each positive list by states + rows + maximum grade. A separating rank
    at a lower depth also suffices at n by inclusion of zero-marker tests.
    """
    require(n >= 0 and a >= 0 and m >= 1, "use nonnegative level and alphabet, size >= 1")
    total = positive = count_mu = rank = cost = 0
    for size in range(1, m + 1):
        for mu in monoids(a, size):
            count_mu += 1
            for base in ("ST", "DD"):
                for length in range(1, size + 1):
                    for target in combinations(range(size), length):
                        total += 1
                        ans = pointlike(mu, base, n, target)
                        require(check_answer(mu, base, n, target, ans), "recheck failed")
                        positive += int(ans.pointlike)
                        if ans.rank is not None:
                            rank = max(rank, ans.rank)
                        if ans.proof is not None:
                            p = ans.proof
                            nodes = list(p.states) + [row.node for row in p.rows]
                            g = max(h for node in nodes for h in node.grades)
                            cost = max(cost, len(p.states) + len(p.rows) + g)
    return dict(level=n, alphabet=a, size_cap=m,
                morphisms=count_mu, instances=total, pointlike=positive,
                max_list_cost=cost, max_marker_rank=rank, sufficient_round=max(cost, rank))


# Independent sparse model of nested carriers for finite tests

# Shapes are tuples of parents with the first entry -1. Different orders
# of incomparable siblings are harmless, since comparison uses weak maps.
@lru_cache(None)
def shapes(width):
    return tuple((-1,) + tail for n in range(1, width + 1)
                 for tail in product(*(range(i) for i in range(1, n))))


@lru_cache(None)
def maps(src, dst):
    ancestors = []
    for v, parent in enumerate(dst):
        ancestors.append({v} | (ancestors[parent] if parent >= 0 else set()))
    return tuple(f for f in product(range(len(dst)), repeat=len(src))
                 if all(f[src[i]] in ancestors[f[i]] for i in range(1, len(src))))


# Colors here are (label, all grades, tuple of generator families).
# A template is (shape, tuple of frozensets of colors).
@lru_cache(None)
def le_color(a, b):
    return a[:2] == b[:2] and all(le_down(x, y) for x, y in zip(a[2], b[2]))


@lru_cache(None)
def le_template(a, b):
    return any(all(all(any(le_color(x, y) for y in b[1][f[i]])
                       for x in profile) for i, profile in enumerate(a[1]))
               for f in maps(a[0], b[0]))


@lru_cache(None)
def le_down(a, b):
    return all(any(le_template(x, y) for y in b) for x in a)


def antichain(items, le):
    ans = []
    for x in items:
        if not any(le(x, y) for y in ans):
            ans = [y for y in ans if not le(y, x)] + [x]
    return frozenset(ans)


class Model:
    def __init__(self, widths, caps):
        self.widths = widths
        self.caps = caps
        self.n = len(widths)

    def allowed(self, color):
        return all(grade <= cap for grade, cap in
                   zip(color[1], self.caps[self.n - len(color[1]):]))

    @lru_cache(None)
    def times(self, a, b):
        if a[1] != b[1]:
            return None
        # Product in a two-element left zero semigroup with adjoined unit 0.
        m = a[0] or b[0]
        start = self.n - len(a[1])
        data = tuple(self.multiply(k, x, y)
                     for k, (x, y) in enumerate(zip(a[2], b[2]), start))
        return m, a[1], data

    @lru_cache(None)
    def multiply(self, k, left, right):
        def generate():
            for shape in shapes(self.widths[k]):
                for l, r in product(left, right):
                    for f, g in product(maps(shape, l[0]), maps(shape, r[0])):
                        entries = []
                        for i, j in zip(f, g):
                            outcomes = (self.times(x, y) for x in l[1][i] for y in r[1][j]
                                        if x[1] == y[1])
                            mark = antichain(outcomes, le_color)
                            if not mark:
                                break
                            entries.append(mark)
                        else:
                            yield shape, tuple(entries)
        return antichain(generate(), le_template)

    @lru_cache(None)
    def restrict(self, a):
        if not self.allowed(a):
            return None
        start = self.n - len(a[1])
        return (a[0], a[1], tuple(self.clip(k, entry)
                                   for k, entry in enumerate(a[2], start)))

    @lru_cache(None)
    def clip(self, k, family):
        def generate():
            for shape in shapes(self.widths[k]):
                for t in family:
                    for f in maps(shape, t[0]):
                        entries = []
                        for i in f:
                            mark = antichain((self.restrict(x) for x in t[1][i]
                                              if self.allowed(x)), le_color)
                            if not mark:
                                break
                            entries.append(mark)
                        else:
                            yield shape, tuple(entries)
        return antichain(generate(), le_template)

    def random_color(self, rng, start, force=None):
        label = rng.randrange(3)
        grades = force if force is not None else tuple(
            rng.randrange(h + 1) for h in self.caps[start:])
        families = []
        for k in range(start, self.n):
            templates = []
            for _ in range(rng.choice((0, 1, 1, 1, 2))):
                shape = rng.choice(shapes(self.widths[k]))
                tags = tuple(frozenset(self.random_color(rng, k + 1)
                                       for _ in range(rng.randint(1, 2))) for _ in shape)
                templates.append((shape, tags))
            families.append(frozenset(templates))
        return label, grades, tuple(families)

    @staticmethod
    def clear():
        for method in (le_template, le_color, le_down, Model.restrict, Model.clip,
                       Model.times, Model.multiply):
            method.cache_clear()


def check_nested(trials=50):
    """Check restrictions across simultaneous changes of widths and caps."""
    rng = random.Random(8192187)
    fine = Model((3, 2, 2), (1, 1, 1))
    mid = Model((2, 2, 1), (1, 0, 1))
    tiny = Model((1, 1, 1), (1, 0, 0))

    def equal(a, b):
        if not (le_color(a, b) and le_color(b, a)):
            raise AssertionError(("inequivalent colors", a, b))

    for _ in range(trials):
        g = (rng.randrange(2), 0, 0)
        x, y, z = (fine.random_color(rng, 0, g) for _ in range(3))
        w = mid.random_color(rng, 0, g)
        a, b, c = [mid.restrict(t) for t in (x, y, z)]
        equal(mid.restrict(w), w)
        equal(tiny.restrict(a), tiny.restrict(x))
        if le_color(w, x) != le_color(w, a) or not le_color(a, x):
            raise AssertionError("restriction failed the lift adjunction")
        ab = fine.times(x, y)
        equal(mid.restrict(ab), mid.times(a, b))
        equal(fine.times(ab, z), fine.times(x, fine.times(y, z)))
        equal(mid.times(mid.times(a, b), c), mid.times(a, mid.times(b, c)))
        # A smaller-grid generator also denotes its lift into the large grid.
        if not le_color(mid.times(a, b), fine.times(a, b)):
            raise AssertionError("multiplication of lifts lost a generator")
        # A fixed-vector idempotent has an idempotent lift after powering.
        # Here every label is idempotent, so inductively u <= u*u.
        # Powers increase, and u=x^k with u*x=u is already idempotent.
        u = x
        for k in range(1, 101):
            nxt = fine.times(u, x)
            if not le_color(u, nxt):
                raise AssertionError("powers decreased in the small model")
            if le_color(nxt, u):
                equal(mid.times(mid.restrict(u), mid.restrict(u)), mid.restrict(u))
                break
            u = nxt
        else:
            raise AssertionError("no idempotent power observed within test range")
        Model.clear()
    return trials


# Input problems and the serialized evidence for Appendix D

EXAMPLES = {
    'cover-st3.json': r"""{
  "basis": "ST",
  "level": 3,
  "language": {
    "transitions": [
      [
        1
      ],
      [
        0
      ]
    ],
    "start": 0,
    "final": [
      0
    ]
  },
  "against": [
    {
      "transitions": [
        [
          1
        ],
        [
          0
        ]
      ],
      "start": 0,
      "final": [
        1
      ]
    },
    {
      "transitions": [
        [
          1
        ],
        [
          2
        ],
        [
          2
        ]
      ],
      "start": 0,
      "final": [
        1
      ]
    }
  ]
}
""",
    'initial-letter-st1.json': r"""{
  "basis": "ST",
  "level": 1,
  "language": {
    "transitions": [
      [
        1,
        2
      ],
      [
        1,
        1
      ],
      [
        2,
        2
      ]
    ],
    "start": 0,
    "final": [
      1
    ]
  }
}
""",
    'initial-letter-st2.json': r"""{
  "basis": "ST",
  "level": 2,
  "language": {
    "transitions": [
      [
        1,
        2
      ],
      [
        1,
        1
      ],
      [
        2,
        2
      ]
    ],
    "start": 0,
    "final": [
      1
    ]
  }
}
""",
    'layers-dd5.evidence.json': r"""{"problem":{"basis":"DD","level":5,"language":{"transitions":[[1,0,0,3,4,5,6,7],[1,1,2,3,4,5,6,7],[2,2,2,0,4,5,6,7],[3,3,3,3,0,5,6,7],[4,4,4,4,4,0,6,7],[5,5,5,5,5,5,0,0],[6,6,6,6,6,6,6,6],[7,7,7,7,7,7,7,7]],"start":0,"final":[6]}},"result":{"member":false},"labels":[2776,2778],"proof":{"states":[[1,[0,0,0,0],[[0],[1],[2],[3],[4]]],[1,[0,0,0],[[],[1],[2],[3],[4]]],[1,[0,0],[[],[],[2],[3],[4]]],[1,[0],[[],[],[],[3],[4]]],[1,[],[[],[],[],[],[4]]],[2,[0,0,0,0],[[5],[6],[7],[8],[9]]],[2,[0,0,0],[[],[6],[7],[8],[9]]],[2,[0,0],[[],[],[7],[8],[9]]],[2,[0],[[],[],[],[8],[9]]],[2,[],[[],[],[],[],[9]]],[3,[0,0,0,0],[[10],[11],[12],[13],[14]]],[3,[0,0,0],[[],[11],[12],[13],[14]]],[3,[0,0],[[],[],[12],[13],[14]]],[3,[0],[[],[],[],[13],[14]]],[3,[],[[],[],[],[],[14]]],[16,[0,0,0,0],[[15],[16],[17],[18],[19]]],[16,[0,0,0],[[],[16],[17],[18],[19]]],[16,[0,0],[[],[],[17],[18],[19]]],[16,[0],[[],[],[],[18],[19]]],[16,[],[[],[],[],[],[19]]],[96,[0,0,0,0],[[20],[21],[22],[23],[24]]],[96,[0,0,0],[[],[21],[22],[23],[24]]],[96,[0,0],[[],[],[22],[23],[24]]],[96,[0],[[],[],[],[23],[24]]],[96,[],[[],[],[],[],[24]]],[59,[0,0,0,0],[[25],[26],[27],[28],[29]]],[59,[0,0,0],[[],[26],[27],[28],[29]]],[59,[0,0],[[],[],[27],[28],[29]]],[59,[0],[[],[],[],[28],[29]]],[59,[],[[],[],[],[],[29]]],[4,[0,0,0,0],[[30],[31],[32],[33],[34]]],[4,[0,0,0],[[],[31],[32],[33],[34]]],[4,[0,0],[[],[],[32],[33],[34]]],[4,[0],[[],[],[],[33],[34]]],[4,[],[[],[],[],[],[34]]],[240,[0,0,0,0],[[35],[36],[37],[38],[39]]],[240,[0,0,0],[[],[36],[37],[38],[39]]],[240,[0,0],[[],[],[37],[38],[39]]],[240,[0],[[],[],[],[38],[39]]],[240,[],[[],[],[],[],[39]]],[659,[0,0,0,0],[[40],[41],[42],[43],[44]]],[659,[0,0,0],[[],[41],[42],[43],[44]]],[659,[0,0],[[],[],[42],[43],[44]]],[659,[0],[[],[],[],[43],[44]]],[659,[],[[],[],[],[],[44]]],[1311,[0,0,0,0],[[45],[46],[47],[48],[49]]],[1311,[0,0,0],[[],[46],[47],[48],[49]]],[1311,[0,0],[[],[],[47],[48],[49]]],[1311,[0],[[],[],[],[48],[49]]],[1311,[],[[],[],[],[],[49]]],[5,[0,0,0,0],[[50],[51],[52],[53],[54]]],[5,[0,0,0],[[],[51],[52],[53],[54]]],[5,[0,0],[[],[],[52],[53],[54]]],[5,[0],[[],[],[],[53],[54]]],[5,[],[[],[],[],[],[54]]],[1312,[0,0,0,0],[[55],[56],[57],[58],[59]]],[1312,[0,0,0],[[],[56],[57],[58],[59]]],[1312,[0,0],[[],[],[57],[58],[59]]],[1312,[0],[[],[],[],[58],[59]]],[1312,[],[[],[],[],[],[59]]],[1314,[0,0,0,0],[[60],[61],[62],[63],[64]]],[1314,[0,0,0],[[],[61],[62],[63],[64]]],[1314,[0,0],[[],[],[62],[63],[64]]],[1314,[0],[[],[],[],[63],[64]]],[1314,[],[[],[],[],[],[64]]],[1998,[0,0,0,0],[[65],[66],[67],[68],[69]]],[1998,[0,0,0],[[],[66],[67],[68],[69]]],[1998,[0,0],[[],[],[67],[68],[69]]],[1998,[0],[[],[],[],[68],[69]]],[1998,[],[[],[],[],[],[69]]],[6,[0,0,0,0],[[70],[71],[72],[73],[74]]],[6,[0,0,0],[[],[71],[72],[73],[74]]],[6,[0,0],[[],[],[72],[73],[74]]],[6,[0],[[],[],[],[73],[74]]],[6,[],[[],[],[],[],[74]]],[1999,[0,0,0,0],[[75],[76],[77],[78],[79]]],[1999,[0,0,0],[[],[76],[77],[78],[79]]],[1999,[0,0],[[],[],[77],[78],[79]]],[1999,[0],[[],[],[],[78],[79]]],[1999,[],[[],[],[],[],[79]]],[2001,[0,0,0,0],[[80],[81],[82],[83],[84]]],[2001,[0,0,0],[[],[81],[82],[83],[84]]],[2001,[0,0],[[],[],[82],[83],[84]]],[2001,[0],[[],[],[],[83],[84]]],[2001,[],[[],[],[],[],[84]]],[2497,[0,0,0,0],[[85],[86],[87],[88],[89]]],[2497,[0,0,0],[[],[86],[87],[88],[89]]],[2497,[0,0],[[],[],[87],[88],[89]]],[2497,[0],[[],[],[],[88],[89]]],[2497,[],[[],[],[],[],[89]]],[7,[0,0,0,0],[[90],[91],[92],[93],[94]]],[7,[0,0,0],[[],[91],[92],[93],[94]]],[7,[0,0],[[],[],[92],[93],[94]]],[7,[0],[[],[],[],[93],[94]]],[7,[],[[],[],[],[],[94]]],[8,[0,0,0,0],[[95],[96],[97],[98],[99]]],[8,[0,0,0],[[],[96],[97],[98],[99]]],[8,[0,0],[[],[],[97],[98],[99]]],[8,[0],[[],[],[],[98],[99]]],[8,[],[[],[],[],[],[99]]],[2498,[0,0,0,0],[[100],[101],[102],[103],[104]]],[2498,[0,0,0],[[],[101],[102],[103],[104]]],[2498,[0,0],[[],[],[102],[103],[104]]],[2498,[0],[[],[],[],[103],[104]]],[2498,[],[[],[],[],[],[104]]],[2775,[0,0,0,0],[[105],[106],[107],[108],[109]]],[2775,[0,0,0],[[],[106],[107],[108],[109]]],[2775,[0,0],[[],[],[107],[108],[109]]],[2775,[0],[[],[],[],[108],[109]]],[2775,[],[[],[],[],[],[109]]],[2897,[0,0,0,0],[[110],[111],[112],[113],[114]]],[2897,[0,0,0],[[],[111],[112],[113],[114]]],[2897,[0,0],[[],[],[112],[113],[114]]],[2897,[0],[[],[],[],[113],[114]]],[2897,[],[[],[],[],[],[114]]],[2778,[0,0,0,0],[[115],[116],[117],[118],[119]]],[2778,[0,0,0],[[],[116],[117],[118],[119]]],[2778,[0,0],[[],[],[117],[118],[119]]],[2778,[0],[[],[],[],[118],[119]]],[2778,[],[[],[],[],[],[119]]],[2927,[0,0,0,0],[[120],[121],[122],[123],[124]]],[2927,[0,0,0],[[],[121],[122],[123],[124]]],[2927,[0,0],[[],[],[122],[123],[124]]],[2927,[0],[[],[],[],[123],[124]]],[2927,[],[[],[],[],[],[124]]],[2776,[0,0,0,0],[[125],[126],[127],[128],[129]]],[2776,[0,0,0],[[],[126],[127],[128],[129]]],[2776,[0,0],[[],[],[127],[128],[129]]],[2776,[0],[[],[],[],[128],[129]]],[2776,[],[[],[],[],[],[129]]],[2776,[],[[],[],[],[],[130,131]]],[2778,[],[[],[],[],[],[130,131]]]],"rows":[[[1,[0,0,0,0,0],[[0],[1],[2],[3],[4]]],["atom",0]],[[2,[0,0,0,0,0],[[5],[6],[7],[8],[9]]],["atom",1]],[[3,[0,0,0,0,0],[[10],[11],[12],[13],[14]]],["atom",2]],[[16,[0,0,0,0,0],[[15],[16],[17],[18],[19]]],["mul",1,2]],[[96,[0,0,0,0,0],[[20],[21],[22],[23],[24]]],["mul",3,0]],[[59,[0,0,0,0,0],[[25],[26],[27],[28],[29]]],["mul",4,2]],[[59,[0,0,0,0,0],[[25],[26],[27],[28],[29]]],["mul",3,5]],[[59,[0,0,0,0,0],[[25],[26],[27],[28],[29]]],["mul",6,3]],[[16,[0,0,0,0,0],[[15],[16],[17],[18],[19]]],["weak",3]],[[16,[1,0,0,0,0],[[25],[16],[17],[18],[19]]],["ins",8,1,[25]]],[[4,[0,0,0,0,0],[[30],[31],[32],[33],[34]]],["atom",3]],[[240,[0,0,0,0,0],[[35],[36],[37],[38],[39]]],["mul",7,10]],[[240,[0,0,0,0,0],[[35],[36],[37],[38],[39]]],["mul",11,3]],[[659,[0,0,0,0,0],[[40],[41],[42],[43],[44]]],["mul",12,10]],[[240,[1,0,0,0,0],[[35],[36],[37],[38],[39]]],["weak",11]],[[4,[1,0,0,0,0],[[30],[31],[32],[33],[34]]],["weak",10]],[[240,[1,0,0,0,0],[[45],[36],[37],[38],[39]]],["mul",14,9]],[[659,[1,0,0,0,0],[[35],[41],[42],[43],[44]]],["mul",16,15]],[[659,[0,0,0,0,0],[[40],[41],[42],[43],[44]]],["mul",11,13]],[[659,[0,0,0,0,0],[[40],[41],[42],[43],[44]]],["mul",18,11]],[[240,[0,0,0,0,0],[[],[36],[37],[38],[39]]],["weak",11]],[[240,[0,1,0,0,0],[[],[41],[37],[38],[39]]],["ins",20,2,[41]]],[[5,[0,0,0,0,0],[[50],[51],[52],[53],[54]]],["atom",4]],[[1312,[0,0,0,0,0],[[55],[56],[57],[58],[59]]],["mul",19,22]],[[1312,[0,0,0,0,0],[[55],[56],[57],[58],[59]]],["mul",23,11]],[[1314,[0,0,0,0,0],[[60],[61],[62],[63],[64]]],["mul",24,22]],[[1312,[0,1,0,0,0],[[],[56],[57],[58],[59]]],["weak",23]],[[5,[0,1,0,0,0],[[],[51],[52],[53],[54]]],["weak",22]],[[1312,[0,1,0,0,0],[[],[66],[57],[58],[59]]],["mul",26,21]],[[1314,[0,1,0,0,0],[[],[56],[62],[63],[64]]],["mul",28,27]],[[1314,[0,0,0,0,0],[[60],[61],[62],[63],[64]]],["mul",23,25]],[[1314,[0,0,0,0,0],[[60],[61],[62],[63],[64]]],["mul",30,23]],[[1312,[0,0,0,0,0],[[],[],[57],[58],[59]]],["weak",23]],[[1312,[0,0,1,0,0],[[],[],[62],[58],[59]]],["ins",32,3,[62]]],[[6,[0,0,0,0,0],[[70],[71],[72],[73],[74]]],["atom",5]],[[1999,[0,0,0,0,0],[[75],[76],[77],[78],[79]]],["mul",31,34]],[[1999,[0,0,0,0,0],[[75],[76],[77],[78],[79]]],["mul",35,23]],[[2001,[0,0,0,0,0],[[80],[81],[82],[83],[84]]],["mul",36,34]],[[1999,[0,0,1,0,0],[[],[],[77],[78],[79]]],["weak",35]],[[6,[0,0,1,0,0],[[],[],[72],[73],[74]]],["weak",34]],[[1999,[0,0,1,0,0],[[],[],[87],[78],[79]]],["mul",38,33]],[[2001,[0,0,1,0,0],[[],[],[77],[83],[84]]],["mul",40,39]],[[2001,[0,0,0,0,0],[[80],[81],[82],[83],[84]]],["mul",35,37]],[[2001,[0,0,0,0,0],[[80],[81],[82],[83],[84]]],["mul",42,35]],[[1999,[0,0,0,0,0],[[],[],[],[78],[79]]],["weak",35]],[[1999,[0,0,0,1,0],[[],[],[],[83],[79]]],["ins",44,4,[83]]],[[7,[0,0,0,0,0],[[90],[91],[92],[93],[94]]],["atom",6]],[[8,[0,0,0,0,0],[[95],[96],[97],[98],[99]]],["atom",7]],[[2498,[0,0,0,0,0],[[100],[101],[102],[103],[104]]],["mul",43,46]],[[2775,[0,0,0,0,0],[[105],[106],[107],[108],[109]]],["mul",48,43]],[[2897,[0,0,0,0,0],[[110],[111],[112],[113],[114]]],["mul",49,47]],[[2897,[0,0,0,0,0],[[110],[111],[112],[113],[114]]],["mul",50,35]],[[2778,[0,0,0,0,0],[[115],[116],[117],[118],[119]]],["mul",51,46]],[[2778,[0,0,0,0,0],[[115],[116],[117],[118],[119]]],["mul",52,50]],[[2897,[0,0,0,1,0],[[],[],[],[113],[114]]],["weak",50]],[[7,[0,0,0,1,0],[[],[],[],[93],[94]]],["weak",46]],[[2897,[0,0,0,1,0],[[],[],[],[123],[114]]],["mul",54,45]],[[2778,[0,0,0,1,0],[[],[],[],[113],[119]]],["mul",56,55]],[[2778,[0,0,0,1,0],[[],[],[],[113],[119]]],["mul",57,54]],[[2776,[0,0,0,0,0],[[125],[126],[127],[128],[129]]],["mul",51,47]],[[2776,[0,0,0,0,0],[[125],[126],[127],[128],[129]]],["mul",59,50]],[[2897,[0,0,0,1,0],[[],[],[],[113],[114]]],["weak",50]],[[8,[0,0,0,1,0],[[],[],[],[98],[99]]],["weak",47]],[[2897,[0,0,0,1,0],[[],[],[],[123],[114]]],["mul",61,45]],[[2776,[0,0,0,1,0],[[],[],[],[113],[129]]],["mul",63,62]],[[2776,[0,0,0,1,0],[[],[],[],[113],[129]]],["mul",64,61]],[[2897,[0,0,0,0,0],[[],[],[],[113],[114]]],["weak",50]],[[2897,[0,0,0,0,1],[[],[],[],[113],[130,131]]],["ins",66,5,[130,131]]],[[2778,[0,0,0,0,1],[[],[],[],[113],[119]]],["weak",58]],[[2778,[0,0,0,0,1],[[],[],[],[113],[130,131]]],["mul",67,68]],[[2776,[0,0,0,0,1],[[],[],[],[113],[129]]],["weak",65]],[[2776,[0,0,0,0,1],[[],[],[],[113],[130,131]]],["mul",67,70]]],"query":67}}
""",
    'parity-dd5.json': r"""{
  "basis": "DD",
  "level": 5,
  "language": {
    "transitions": [
      [
        1
      ],
      [
        0
      ]
    ],
    "start": 0,
    "final": [
      0
    ]
  }
}
""",
}


# Frozen text fixture for the numbered-source assembly regression only.
# The input is a compressed UTF-8 JSON dictionary of eleven source texts.
# It is never executed. The paper is distributed separately as main.tex.
_ASSEMBLY_INPUT = b"""\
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
"""


def manuscript():
    texts = json.loads(zlib.decompress(base64.b64decode(_ASSEMBLY_INPUT)))
    chapters = sorted(texts)
    if [c[:2] for c in chapters] != ["%02d" % i for i in range(11)]:
        raise ValueError("unexpected set of chapter files")
    parts = []
    for c in chapters:
        s = texts[c].strip()
        s = re.sub(r"\]\((\d\d-[^)]*\.md)\)", r"](chapters/\1)", s)
        s = s.replace("](../", "](")
        # Use dollar delimiters in the standalone copy for GitHub math.
        s = re.sub(r"\\\((.*?)\\\)", lambda m: "$" + m[1] + "$", s)
        s = s.replace(r"\[", "$$").replace(r"\]", "$$")
        parts.append(s)
    return "\n\n---\n\n".join(parts) + "\n"


# Finite tests

#!/usr/bin/env python3



EMPTY = DFA(((),), 0, frozenset())
EPS = DFA(((),), 0, frozenset({0}))
EVEN = DFA(((1,), (0,)), 0, frozenset({0}))
ODD = replace(EVEN, final=frozenset({1}))
ONE = DFA(((1,), (2,), (2,)), 0, frozenset({1}))
STARTS = DFA(((1, 2), (1, 1), (2, 2)), 0, frozenset({1}))
MU, _ = recognize([EVEN])
ZERO = Morphism(((0,),), 0, (), (0,))


def fork_certificate(block_reset=False, omit_flank=False):
    """An insertion at 4. The only possible joined row needs a transfer.

    The source 1-branch can have any number of two kinds of 2-children.
    One can carry arbitrary 3-chains and 4-chains. The other carries h4=2.
    Only when the latter occurs is a switch to h2=1 needed. It lowers
    the maximum h4, unless block_reset leaves another h4=2 at the root.
    """
    def groups(*sets):
        return tuple(frozenset(x) for x in sets)
    h = 2 if block_reset else 0
    states = (
        Node(0, (), groups([], [], [], [0])),            # 0 arbitrary 4-paths and forks
        Node(0, (0,), groups([], [], [1], [])),         # 1 long 3-branch
        Node(0, (0, 0), groups([], [], [1], [0])),      # 2 first kind
        Node(0, (0, 2), groups([], [], [], [])),        # 3 second kind
        Node(0, (0, 1), groups([], [], [], [])),        # 4 lowered second kind
        Node(0, (0, 0, h), groups([], [2, 3], [], [])), # 5 old branch
        Node(0, (0, 0, h), groups([], [2], [], [])),    # 6 no reset
        Node(0, (1, 0, h), groups([], [2, 4], [], [])), # 7 with reset
        Node(0, (0,), groups([], [], [], [] if omit_flank else [0])),  # 8 old word
    )
    old = Node(0, (0, 0, 0, 0), groups([5], [], [], [0]))
    middle = Node(0, (0, 0, 0, 0), groups([6, 7], [], [8], [0]))
    new = Node(0, (0, 0, 0, 1), groups([], [], [], [0]))
    rows = (Row(old, ("atom", -1)), Row(middle, ("atom", -1)),
            Row(new, ("ins", 0, 4, frozenset({0}))))
    return Certificate(states, rows, 2)


def words(arity, length):
    for r in range(length + 1):
        yield from product(range(arity), repeat=r)


@lru_cache(None)
def direct_type(basis, depth, rank, word):
    if depth == 0:
        return bool(word) if basis == "DD" else False
    ans = []
    for r in range(rank + 1):
        patterns = set()
        for cuts in combinations(range(len(word)), r):
            last = 0
            terms = []
            for i in cuts:
                terms += [direct_type(basis, depth - 1, rank, word[last:i]), word[i]]
                last = i + 1
            terms.append(direct_type(basis, depth - 1, rank, word[last:]))
            patterns.add(tuple(terms))
        ans.append(frozenset(patterns))
    return tuple(ans)


# Trees for checking the descent independently. A node is a pair of a grade
# vector (zero padding at missing indices) and (edge index, child) entries.
def skeleton(tree, j):
    yield tree
    for i, t in tree[1]:
        if i == j:
            yield from skeleton(t, j)


def raw_max(tree, low):
    g, edges = tree
    data = [g]
    data.extend(raw_max(t, low) for i, t in edges if i >= low)
    return tuple(map(max, zip(*data)))


def local(tree, j):
    return tree[0], tuple((i, t) for i, t in tree[1] if i >= j)


def weight(t, j):
    if j > len(t[0]):
        return ()
    def paths(u):
        w = weight(local(u, j + 1), j + 1)
        yield (w,)
        for k, v in u[1]:
            if k == j:
                for path in paths(v):
                    yield (w,) + path
    return (max(tuple(sorted(path, reverse=True)) for path in paths(t)),
            raw_max(t, j)[j:][::-1], t[0][j - 1])


def direct_safe(old, new, j):
    if j > len(old[0]):
        return True
    if not all(direct_safe(local(a, j + 1), local(b, j + 1), j + 1)
               for a, b in zip(skeleton(old, j), skeleton(new, j))):
        return False
    def grades(t):
        yield t[0][j:]
        for _, c in t[1]:
            yield from grades(c)
    same = list(grades(old)) == list(grades(new))
    return ((same and new[0][j - 1] <= old[0][j - 1]) or
            raw_max(new, j)[j:][::-1] < raw_max(old, j)[j:][::-1])


def branch_safe(old, new, j):
    return all(direct_safe(local(a, j + 1), local(b, j + 1), j + 1)
               for a, b in zip(skeleton(old, j), skeleton(new, j)))


def random_tree(rng, n, edge, budget):
    g = (0,) * edge + tuple(rng.randrange(4) for _ in range(edge, n))
    entries = []
    if budget:
        for _ in range(rng.randrange(3)):
            i = rng.randint(max(1, edge), n)
            entries.append((i, random_tree(rng, n, i, budget - 1)))
    return g, tuple(entries)


def backward_join(rng, tree, i, selected):
    # Selected is also retained as a flank. Duplicate every old forest.
    g, edges = tree
    n = len(g)
    if i == 1:
        return (rng.randrange(4),) + selected[0][1:], selected[1]
    w = ((0,) * (i - 1) + (g[i - 1] - 1,) + g[i:],
         tuple((k, t) for k, t in edges * 2 if k >= i - 1))
    bg = tuple(rng.randrange(4) for _ in range(i)) + selected[0][i:]
    return bg, (selected[1] + ((i - 1, w),)
                + tuple((k, t) for k, t in edges * 2 if k < i - 1))


class CertificateTests(unittest.TestCase):
    def test_one_shot_target_iterators(self):
        mu, _ = recognize([EVEN])
        c = elementary_proof(mu, 1, {0})
        for base in ("DD", "ST"):
            with self.subTest(basis=base):
                with self.assertRaisesRegex(Invalid, "misses a finite path"):
                    Checker(mu, base, 1, c).check(iter([0, 1]))
                with self.assertRaisesRegex(Invalid, "bad target set"):
                    Checker(mu, base, 1, c).check(iter([]))
                for x in (0, 1):
                    proof = elementary_proof(mu, 1, {x})
                    self.assertTrue(Checker(mu, base, 1, proof).check(iter([x])))
                # The first step succeeds. The next subset has no outgoing edge.
                terminal = Node(0, (), (frozenset(),))
                search = Checker(mu, base, 1, Certificate((terminal,), (), 0))
                self.assertFalse(search.all_paths(frozenset({0}), iter([0])))

    def test_group_with_context(self):
        # Letter 0 resets both states. Letter 1 interchanges the two.
        # On the mixed alphabet, the transformations are two constants,
        # which are not in a common subgroup, but arise by a left context.
        dfa = DFA(((0, 1), (0, 0)), 0, frozenset({0}))
        mu, _ = recognize([dfa])
        labels = frozenset(i for i, mask in enumerate(mu.alph) if mask == 3)
        self.assertEqual(len(labels), 2)
        self.assertIsNone(subgroup_containing(mu, labels))
        proof = context_proof(mu, 5, labels)
        self.assertIsNotNone(proof)
        for base in ("ST", "DD"):
            self.assertTrue(check(mu, base, 5, proof, labels))

    def test_parity_through_six(self):
        for n in range(1, 7):
            proof = elementary_proof(MU, n, {1, 2})
            self.assertEqual({row.rule[2] for row in proof.rows if row.rule[0] == "ins"},
                             set(range(1, n + 1)))
            for base in ("ST", "DD"):
                c = Checker(MU, base, n, proof)
                self.assertTrue(c.check({1, 2}))
                if n > 1:
                    self.assertGreater(c.stats["joins"], 0)

    def test_spurious_parity_proposals_rejected(self):
        n = 4
        p = elementary_proof(MU, n, {1, 2})
        q = p.query
        rows = list(p.rows)
        old = rows[q].rule[1]
        rows[q] = replace(rows[q], node=replace(rows[q].node, grades=rows[old].node.grades))
        broken = replace(p, rows=tuple(rows))
        with self.assertRaisesRegex(Invalid, "advance grade"):
            Checker(MU, "ST", n, broken).check_row(q)
        # The full checker can already fail at an earlier cyclic reference.
        with self.assertRaises(Invalid):
            check(MU, "ST", n, broken, {1, 2})
        with self.assertRaisesRegex(Invalid, "path"):
            check(MU, "DD", n, p, {0, 1})
        rows[q] = Row(p.rows[q].node, ("weak", q))
        with self.assertRaisesRegex(Invalid, "not earlier"):
            check(MU, "DD", n, replace(p, rows=tuple(rows)), {1, 2})

    def test_off_path_reset_and_predecessor(self):
        cert = fork_certificate()
        c = Checker(ZERO, "DD", 4, cert)
        self.assertTrue(c.check({0}))
        self.assertGreater(c.stats["transfers"], 0)
        for variant in [fork_certificate(block_reset=True), fork_certificate(omit_flank=True)]:
            with self.assertRaisesRegex(Invalid, "joint"):
                check(ZERO, "DD", 4, variant, {0})

    def test_fork_does_not_distribute(self):
        # Every tree of height one with just a single child is accepted by
        # some alternative. The two children cannot both occur at that root.
        def v(m, *qs):
            return Node(m, (), (frozenset(qs),))
        states = (v(0, 3, 4), v(0, 3), v(0, 4), v(1), v(2))
        c = Checker(MU, "DD", 1, Certificate(states, (), 0))
        self.assertFalse(c.includes(frozenset({0}), frozenset({1, 2})))
        self.assertTrue(c.includes(frozenset({1, 2}), frozenset({0})))

    def test_paths_are_not_pairs(self):
        def v(m, *qs):
            return Node(m, (), (frozenset(qs),))
        # a->b and b->a witnessed on separate components
        states = (v(1, 0, 1), v(2, 1), v(2, 2, 3), v(1, 3))
        c = Checker(MU, "DD", 1, Certificate(states, (), 0))
        self.assertFalse(c.all_paths(frozenset(range(4)), {1, 2}))
        self.assertTrue(c.all_paths(frozenset({0}), {1}))

    def test_scattered_and_dd_atom_difference(self):
        mu, _ = recognize([STARTS])
        p = scattered_proof(mu, frozenset({3, 4}))
        self.assertTrue(check(mu, "ST", 1, p, {3, 4}))
        with self.assertRaises(Invalid):
            check(mu, "DD", 1, p, {3, 4})

    def test_small_enumeration(self):
        codes = GridCodes(ZERO, 1, (1,), 1, 0)
        proofs = {codes.decode(i) for i in range(codes.count)}
        self.assertEqual(len(proofs), codes.count)
        accepted = 0
        for p in proofs:
            try:
                accepted += int(check(ZERO, "ST", 1, p, {0}))
            except Invalid:
                pass
        self.assertEqual(accepted, 1)


class SearchTests(unittest.TestCase):
    def test_standalone_manuscript(self):
        self.assertEqual(hashlib.sha256(manuscript().encode("utf-8")).hexdigest(),
                         "43b58cd80c254058faeb600a387138cb8804b7f939de191ea68d2129e25363af")

    def test_small_uniform_bound(self):
        data = witness_bound(5, 2, 5)
        self.assertEqual((data["morphisms"], data["instances"], data["pointlike"]),
                         (9, 526, 92))
        self.assertEqual((data["max_list_cost"], data["max_marker_rank"]), (104, 2))

    def test_action_products_match_explicit_tables(self):
        for inputs in [[EPS], [EVEN, ONE], [layers(1)], [layers(2)]]:
            slow, r0 = recognize(inputs, compressed=False)
            fast, r1 = recognize(inputs, compressed=True)
            slow.validate()
            fast.validate()
            self.assertEqual((slow.unit, slow.letters, slow.alph, r0),
                             (fast.unit, fast.letters, fast.alph, r1))
            for i, row in enumerate(slow.mul):
                self.assertEqual(tuple(fast.mul[i]), row)

    def test_all_binary_two_state_dfas(self):
        # On two states a letter is a flip, identity, or constant.
        # A flip forces parity on a unary restriction for a proper
        # nonempty final subset. Otherwise the last reset wins. If both
        # reset letters occur, this is a last-letter test, outside ST 1,
        # in DD 1 and ST 2. With just one reset, occurrence suffices.
        for cells in product(range(2), repeat=4):
            rows = cells[:2], cells[2:]
            letters = list(zip(*rows))
            flip = (1, 0) in letters
            last = (0, 0) in letters and (1, 1) in letters
            for start, final in product((0, 1), subsets(range(2))):
                d = DFA(rows, start, final)
                for base, n in (("ST", 1), ("DD", 1), ("ST", 2), ("ST", 5), ("DD", 5)):
                    want = (len(final) != 1 or
                            (not flip and not (base == "ST" and n == 1 and last)))
                    self.assertEqual(member(base, n, d), want, (d, base, n))

    def test_rank_machine_by_all_cuts(self):
        for b, n, r in product(("ST", "DD"), range(4), range(3)):
            machine = Tests(b, n, r)
            forward, reverse = {}, {}
            for w in words(2, 5):
                cell = machine.state(w)
                t = direct_type(b, n, r, w)
                self.assertEqual(forward.setdefault(cell, t), t)
                self.assertEqual(reverse.setdefault(t, cell), cell)

    def test_base_and_empty_alphabet(self):
        self.assertFalse(member("ST", 0, EVEN))
        self.assertTrue(member("DD", 0, DFA(((1,), (1,)), 0, frozenset({0}))))
        self.assertTrue(member("DD", 5, EPS))
        self.assertTrue(coverable("ST", 4, EMPTY, []))
        self.assertFalse(coverable("ST", 4, EPS, []))
        self.assertTrue(coverable("ST", 2, EPS, [EPS, EMPTY]))
        self.assertFalse(coverable("DD", 3, EPS, [EPS, EPS]))

    def test_queries_with_rechecked_evidence(self):
        for base, n in product(("ST", "DD"), (1, 2, 5)):
            answer = pointlike(MU, base, n, {1, 2})
            self.assertTrue(answer.pointlike)
            self.assertTrue(check_answer(MU, base, n, {1, 2}, answer))
            self.assertFalse(separated(MU, base, min(n, 2), 2, {1, 2}))
            mu, _ = recognize([ONE])
            answer = pointlike(mu, base, n, {1, 2})
            self.assertFalse(answer.pointlike)
            self.assertTrue(check_answer(mu, base, n, {1, 2}, answer))

    def test_membership_and_covering(self):
        self.assertFalse(member("ST", 1, STARTS))
        self.assertTrue(member("ST", 2, STARTS))
        self.assertTrue(member("DD", 1, STARTS))
        self.assertTrue(member("DD", 7, STARTS))
        self.assertTrue(member("ST", 1, ONE))
        self.assertFalse(coverable("DD", 5, EVEN, [ODD]))
        self.assertTrue(coverable("ST", 3, EVEN, [ODD, ONE]))
        self.assertFalse(coverable("DD", 4, ODD, [ODD, ONE]))
        self.assertFalse(member("ST", 5, EVEN))


class AperiodicTests(unittest.TestCase):
    def test_blocks_against_direct_definition(self):
        def blocks(word, delimiters):
            start = 0
            for p, a in enumerate(word):
                if a in delimiters:
                    yield word[start:p], a
                    start = p + 1

        def no_hit(j, w):
            if not j:
                return 0 in w
            return not any(no_hit(j - 1, t) for t, _ in blocks(w, {j + 1}))

        rng = random.Random(2817)
        for n in range(1, 7):
            d = layers(n)
            cases = list(words(n + 3, 4))
            cases.extend(tuple(rng.randrange(n + 3) for _ in range(60)) for _ in range(200))
            for w in cases:
                first = next((a for t, a in blocks(w, {n + 1, n + 2}) if no_hit(n - 1, t)),
                             None)
                q = d.start
                for c in w:
                    q = d.transitions[q][c]
                self.assertEqual(q in d.final, first == n + 1, (n, w))

    def test_all_insertion_indices_without_groups(self):
        for n in range(1, 7):
            mu, p, labels = instance(n)
            self.assertEqual({row.rule[2] for row in p.rows if row.rule[0] == "ins"},
                             set(range(1, n + 1)))
            self.assertIsNone(subgroup_containing(mu, labels))
            # Aperiodicity by direct testing on every reachable action.
            for m in range(len(mu.mul)):
                x = m
                for _ in range(n + 3):
                    if mu.mul[x][m] == x:
                        break
                    x = mu.mul[x][m]
                else:
                    self.fail(("periodic action", n, m))
            for base in ("ST", "DD"):
                ans = pointlike(mu, base, n, labels, proposal=p)
                self.assertTrue(ans.pointlike)
                self.assertTrue(check_answer(mu, base, n, labels, ans))
            if n >= 2:
                # Delete both late cyclic witnesses. Neither can be supplied
                # by any of the purely constant earlier permissions.
                with self.assertRaisesRegex(Invalid, "joint"):
                    check(mu, "DD", n, replace(p, rows=p.rows[:p.query + 1]), labels)


class EvidenceTests(unittest.TestCase):
    def test_example_bundles(self):
        for raw in EXAMPLES.values():
            item = json.loads(raw)
            if "problem" in item:
                bundle = item
            else:
                bundle = json.loads(json.dumps(prove(item)))
            self.assertEqual(recheck(bundle), bundle["result"])
        for base in ("ST", "DD"):
            for against in ([], [{"transitions": [[]], "start": 0, "final": [0]}]):
                for final in ([], [0]):
                    p = dict(basis=base, level=0, against=against,
                             language=dict(transitions=[[]], start=0, final=final))
                    self.assertEqual(recheck(prove(p)), {"coverable": not final})

    def test_level_five_archive_and_corruptions(self):
        raw = EXAMPLES["layers-dd5.evidence.json"]
        bundle = json.loads(raw)
        self.assertEqual(bundle, layer_bundle(5, "DD"))
        self.assertEqual(recheck(bundle), {"member": False})
        self.assertEqual(bundle["labels"], [2776, 2778])
        self.assertEqual([i for i, (_, rule) in enumerate(bundle["proof"]["rows"])
                          if rule[0] == "ins"], [9, 21, 33, 45, 67])
        with self.assertRaisesRegex(Invalid, "misses"):
            recheck(dict(bundle, labels=[2776]))
        with self.assertRaisesRegex(Invalid, "missing"):
            recheck({k: v for k, v in bundle.items() if k != "proof"})
        with self.assertRaisesRegex(Invalid, "wrong type"):
            recheck(dict(bundle, result={"coverable": False}))
        with self.assertRaisesRegex(Invalid, "not excluded"):
            recheck(dict(bundle, result={"member": True}, tests=[]))
        bundle["proof"]["rows"] = bundle["proof"]["rows"][:-4]
        with self.assertRaisesRegex(Invalid, "joint"):
            recheck(bundle)

    def test_short_test_menu_is_rejected(self):
        bundle = prove(json.loads(EXAMPLES["initial-letter-st2.json"]))
        self.assertEqual(recheck(bundle), {"member": True})
        with self.assertRaisesRegex(Invalid, "not excluded"):
            recheck(dict(bundle, tests=[[1, 1]]))
        with self.assertRaisesRegex(Invalid, "out of range"):
            recheck(dict(bundle, tests=[[3, 1]]))


class DescentTests(unittest.TestCase):
    def test_maximum_beyond_the_largest_path(self):
        leaf = (0, 0, 0, 0), ()
        longer = (0, 0, 0, 0), ((4, leaf),)
        def fork(h2, h4, also_at_root):
            short = (0, 0, 0, h4), ()
            return (0, h2, 0, also_at_root), ((2, longer), (2, short))

        for other in (0, 2):
            before, after = fork(0, 2, other), fork(1, 1, other)
            old, new = weight(before, 2), weight(after, 2)
            self.assertEqual(old[0], new[0])
            self.assertEqual(new[1] < old[1], other == 0)
            self.assertGreater(new[2], old[2])
            self.assertEqual(direct_safe(before, after, 2), other == 0)
            self.assertEqual(new < old, other == 0)

    def test_joined_multisets(self):
        rng = random.Random(184319)
        for n in range(1, 8):
            for _ in range(80):
                i = rng.randint(1, n)
                g, edges = random_tree(rng, n, 0, 4)
                g = g[:i - 1] + (1 + rng.randrange(3),) + g[i:]
                middle = random_tree(rng, n, i, 3)
                old = (g, edges + ((i, middle),))
                new = backward_join(rng, old, i, middle)
                self.assertLess(weight(new, 1), weight(old, 1))

    def test_transfer_summaries_against_literal_trees(self):
        # Small finite trees with all possible combinations of the two
        # child kinds. Output evaluation here uses the definition directly.
        for block in (False, True):
            states = fork_certificate(block_reset=block).states
            transfer = Transfers(4, states)
            for goals in (set(), {5}, {6}, {7}, {6, 7}):
                def tree(root, children):
                    return ((0,) + states[root].grades,
                            tuple((2, ((0, 0) + states[t].grades, ())) for t in children))
                ok = True
                for length in range(4):
                    for src_kids in product([2, 3], repeat=length):
                        old = tree(5, src_kids)
                        possible = False
                        for target in goals:
                            for kids in product(states[target].at(2), repeat=length):
                                new = tree(target, kids)
                                if branch_safe(old, new, 1):
                                    self.assertLessEqual(weight(new, 2), weight(old, 2))
                                    possible = True
                        ok &= possible
                self.assertEqual(transfer.includes(1, {5}, goals), ok)



def subsets(values):
    data = tuple(values)
    for r in range(len(data) + 1):
        for group in combinations(data, r):
            yield frozenset(group)


class ChainCarrier:
    """Exact Chapter 5 carrier for K=1 or 2 (all shapes are chains).
    Vertex colors are pairs (grade, bit), multiplied by XOR at equal grade.
    """
    def __init__(self, k, grades):
        letters = [(h, x) for h in grades for x in (0, 1)]
        nonempty = [s for s in subsets(letters) if s]
        self.templates = [t for r in range(1, k + 1) for t in product(nonempty, repeat=r)]
        self.lower = {t: frozenset(u for u in self.templates if self.le(u, t))
                      for t in self.templates}
        self.elements = {frozenset()}
        for down in self.lower.values():
            self.elements.update([s | down for s in self.elements])
        self.one = self.lower[(frozenset((h, 0) for h in grades),)]

    @staticmethod
    def le(u, v):
        return any(all(u[i] <= v[j] for i, j in enumerate(image))
                   for image in combinations_with_replacement(range(len(v)), len(u)))

    @lru_cache(None)
    def mul(self, a, b):
        data = set()
        for t in a:
            for u in b:
                if len(t) != len(u):
                    continue
                result = tuple(frozenset((h, x ^ y) for h, x in s for g, y in r if g == h)
                               for s, r in zip(t, u))
                if all(result):
                    data.update(self.lower[result])
        return frozenset(data)


class CarrierTests(unittest.TestCase):
    def test_nested_restrictions(self):
        self.assertEqual(check_nested(12), 12)

    def test_weak_homomorphisms_and_projection(self):
        small = ChainCarrier(1, [0])
        for big in (ChainCarrier(2, [0]), ChainCarrier(1, [0, 1])):
            def project(a):
                return frozenset(t for t in a if t in small.lower)
            self.assertEqual(project(big.one), small.one)
            for a in big.elements:
                self.assertEqual(big.mul(a, big.one), a)
                self.assertEqual(big.mul(big.one, a), a)
                for b in big.elements:
                    ab = big.mul(a, b)
                    self.assertIn(ab, big.elements)
                    self.assertEqual(project(ab), small.mul(project(a), project(b)))
                    for c in big.elements:
                        self.assertEqual(big.mul(ab, c), big.mul(a, big.mul(b, c)))

    def test_strict_ideal_drop(self):
        d = ChainCarrier(2, [0])
        trials = 0
        for e in d.elements:
            if d.mul(e, e) != e:
                continue
            for p in d.elements:
                if not e <= p:
                    continue
                f = d.mul(d.mul(e, p), e)
                self.assertLessEqual(e, f)
                if e == f:
                    continue
                trials += 1
                self.assertFalse(any(d.mul(d.mul(x, f), y) == e
                                     for x in d.elements for y in d.elements))
        self.assertGreater(trials, 0)

    def test_two_sided_finite_observations(self):
        # Contexts distinguish all principal tests. Mutual implication must
        # be stable under multiplication even when it merges values.
        d = ChainCarrier(2, [0])
        pairs = list(product(d.elements, repeat=2))
        nontrivial = False
        for goal in d.elements:
            signature = {a: frozenset((x, y) for x, y in pairs
                                      if goal <= d.mul(d.mul(x, a), y))
                         for a in d.elements}
            for a, b in pairs:
                if signature[a] <= signature[b]:
                    if goal <= a:
                        self.assertLessEqual(goal, b)
                    if a != b and signature[a] == signature[b]:
                        nontrivial = True
                    for x in d.elements:
                        self.assertLessEqual(signature[d.mul(x, a)], signature[d.mul(x, b)])
                        self.assertLessEqual(signature[d.mul(a, x)], signature[d.mul(b, x)])
        self.assertTrue(nontrivial)


    def test_negative_helpers_freeze_one_shot_iterators(self):
        # Direct calls to separated(), finite_steps(), and negative() must
        # materialize one-shot iterators and lists once before searching.
        for basis in ("ST", "DD"):
            self.assertFalse(separated(MU, basis, 1, 1, {1, 2}))
            self.assertFalse(separated(MU, basis, 1, 1, iter([1, 2])))
            self.assertFalse(separated(MU, basis, 1, 1, [1, 2]))
            self.assertFalse(separated(MU, basis, 1, 1, (1, 2)))
            self.assertFalse(check_answer(MU, basis, 1, iter([1, 2]),
                                          Answer(False, rank=1, depth=1)))
            # Advance negative() past the first inconclusive rank on a one-shot iterator
            gen_set = negative(MU, basis, 1, {1, 2})
            gen_iter = negative(MU, basis, 1, iter([1, 2]))
            for _ in range(48):
                self.assertIsNone(next(gen_set))
                self.assertIsNone(next(gen_iter))
            with self.assertRaises(ValueError):
                separated(MU, basis, 1, 1, iter([]))
            with self.assertRaises(ValueError):
                separated(MU, basis, 1, 1, iter([999]))
        # Multi-rank separation with one-shot iterator (must survive rank 1 -> higher rank)
        mu_one, _ = recognize([ONE])
        gen = negative(mu_one, "DD", 2, iter([1, 2]))
        res = None
        while True:
            try:
                next(gen)
            except StopIteration as stop:
                res = stop.value
                break
        self.assertEqual(res, (1, 1))
        self.assertTrue(separated(mu_one, "DD", 1, 1, iter([1, 2])))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] in ("check", "prove", "layers"):
        try:
            main()
        except (ValueError, KeyError, IndexError, TypeError, AttributeError) as exc:
            sys.exit("Rejected: {}".format(exc))
    else:
        unittest.main(verbosity=2)

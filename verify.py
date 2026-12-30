#!/usr/bin/env python3
"""Integer-level covering, membership, evidence checking and finite tests.

Run python3 -B verify.py for the suite. Import this file for member, coverable,
pointlike, prove, recheck, tree_model, layer_bundle and witness_bound. All data are local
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
        require(m and type(self.unit) is int and self.unit in ids and len(self.alph) == m,
                "bad monoid sizes")
        require(all(type(x) is int and x >= 0 for x in self.alph), "bad letter masks")
        require(self.alph[self.unit] == 0, "bad alphabet at the identity")
        for a, x in enumerate(self.letters):
            require(type(x) is int and x in ids and self.alph[x] == 1 << a, "bad letter image")
        for x, row in enumerate(self.mul):
            require(len(row) == m and all(type(y) is int and y in ids for y in row), "bad table")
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


def _array(values):
    """A serialized array must not acquire meaning by iterating a JSON object."""
    require(isinstance(values, (list, tuple)), "expected an array")
    return values


def _index_set(values):
    """Check every serialized index before equal values can collapse."""
    indices = set()
    for value in _array(values):
        require(type(value) is int and value >= 0, "bad index")
        indices.add(value)
    return frozenset(indices)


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
        require(basis in ("ST", "DD") and type(level) is int and level > 0, "bad hierarchy")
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

    def check_rules(self):
        """Validate the whole list independently of the choice of query."""
        for i in range(len(self.rows)):
            try:
                self.check_row(i)
            except Invalid as exc:
                raise Invalid("row {}: {}".format(i, exc)) from exc

    def check(self, labels):
        labels = tuple(labels)
        require(labels and all(type(x) is int and 0 <= x < len(self.mu.mul) for x in labels),
                "bad target set")
        require(type(self.query) is int and 0 <= self.query < len(self.rows), "no query row")
        self.check_rules()
        require(self.all_paths(self.rows[self.query].node.at(self.n), labels),
                "query misses a finite path")
        return True


def check(morphism, basis, level, cert, labels):
    morphism.validate()
    return Checker(morphism, basis, level, cert).check(labels)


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


def _graded_lists(mu, n):
    """Pair each list with every grade bound large enough to encode it."""
    for bound in count(2):
        for s in range(1, bound):
            for r in range(1, bound - s + 1):
                g = bound - s - r
                for sorts in product(range(1, n + 1), repeat=s):
                    if n not in sorts:    # full tree and nonempty path queries both need sort n
                        continue
                    codes = GridCodes(mu, n, sorts, r, g)
                    for number in range(codes.count):
                        yield g, codes.decode(number)


def certificates(mu, n):
    """Exhaust all finite proof objects, in finite batches of increasing size."""
    for _, cert in _graded_lists(mu, n):
        yield cert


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




@dataclass(frozen=True)
class DFA:
    transitions: Tuple[Tuple[int, ...], ...]
    start: int
    final: FrozenSet[int]

    @classmethod
    def from_dict(cls, d):
        table = tuple(tuple(_array(r)) for r in _array(d["transitions"]))
        return cls(table, d["start"], _index_set(d["final"]))

    def validate(self):
        q = len(self.transitions)
        require(q and type(self.start) is int and self.start in range(q)
                and all(type(x) is int and x in range(q) for x in self.final), "bad DFA")
        k = len(self.transitions[0])
        for row in self.transitions:
            require(len(row) == k and all(type(x) is int and x in range(q) for x in row),
                    "bad transition")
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
        require(basis in ("ST", "DD") and type(n) is int and n >= 0
                and type(r) is int and r >= 0, "bad bounds")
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


@dataclass(frozen=True)
class TreeModel:
    """Points of a finite approximation and their positive successor sets.

    A single point must serve all edges incident to a vertex. Agreement at
    index i means mutual reachability in the i-th preorder.
    """
    labels: Tuple[int, ...]
    successors: Tuple[Tuple[FrozenSet[int], ...], ...]

    def realizes(self, labels, edges):
        """One label per vertex, then (parent, index, agree) for vertices 1,... .

        Parents precede their children. Indices along a path may decrease.
        Only a certified model decides the question over profinite words.
        """
        labels, edges = tuple(labels), tuple(edges)
        require(len(labels) == 1 + len(edges), "expected a nonempty rooted tree")
        require(all(type(x) is int and x >= 0 for x in labels), "bad label")
        options = [{p for p, x in enumerate(self.labels) if x == label}
                   for label in labels]
        for child in range(len(edges), 0, -1):
            parent, i, agree = edges[child - 1]
            require(type(parent) is int and 0 <= parent < child and
                    type(i) is int and 1 <= i <= len(self.successors) and
                    type(agree) is bool, "bad tree edge")
            le = self.successors[i - 1]
            options[parent] = {p for p in options[parent]
                               if any(q in le[p] and (not agree or p in le[q])
                                      for q in options[child])}
        return bool(options[0])


def _approximation(mu, basis, n, r):
    """Reachable (label,signature) pairs, with inclusion at each level."""
    machine = Tests(basis, n, r)
    points = [(mu.unit, 0)]
    seen = set(points)
    for m, q in points:
        for letter, a in enumerate(mu.letters):
            point = mu.mul[m][a], machine.read(q, letter)
            if point not in seen:
                seen.add(point)
                points.append(point)

    levels = []
    ids = [q for _, q in points]
    for i in range(n, 0, -1):
        vectors = [machine.pool[i][q] for q in ids]
        levels.append(tuple(frozenset(t for t, w in enumerate(vectors)
                                      if all(a <= b for a, b in zip(v, w)))
                            for v in vectors))
        # The unique zero-marker tuple records the whole lower signature.
        ids = [next(iter(v[0]))[0] for v in vectors]
    return TreeModel(tuple(m for m, _ in points), tuple(reversed(levels)))


def _supports_model(model, cert):
    """Inclusion on nondecreasing positive trees after grade erasure.

    At every state arbitrary lists of allowed children can coexist.
    Thus one surviving target alternative must serve all such children.
    """
    live = [{t for t, node in enumerate(cert.states) if node.label == label}
            for label in model.labels]

    def fits(p, node):
        return all(not live[q].isdisjoint(node.at(i))
                   for i in range(max(1, node.sort), len(model.successors) + 1)
                   for q in model.successors[i - 1][p])

    while True:
        new = [{t for t in states if fits(p, cert.states[t])}
               for p, states in enumerate(live)]
        if new == live:
            break
        live = new
    return all(any(row.node.label == label and fits(p, row.node) for row in cert.rows)
               for p, label in enumerate(model.labels))


def tree_model(mu, basis, n, proposal=None):
    """Return (least marker bound, exact TreeModel, supporting certificate).

    A proposal is (bound, certificate). The list must pass all the rules,
    but its path-query field is unused. Without a proposal this implements
    the exhaustive existence argument in Section 9.6.
    """
    mu.validate()
    require(basis in ("ST", "DD") and type(n) is int and n > 0,
            "expected a positive level")
    candidates = (_graded_lists(mu, n) if proposal is None else (proposal,))
    for r, cert in candidates:
        try:
            Checker(mu, basis, n, cert).check_rules()
        except Invalid:
            if proposal is not None:
                raise
            continue
        model = _approximation(mu, basis, n, r)
        if not _supports_model(model, cert):
            if proposal is not None:
                raise Invalid("list misses a tree in the finite model")
            continue
        # The checked list now accepts exactly the true positive trees.
        # Refinement makes inclusion monotone in the marker bound.
        low = -1
        while low + 1 < r:
            mid = (low + r) // 2
            candidate = _approximation(mu, basis, n, mid)
            if _supports_model(candidate, cert):
                r, model = mid, candidate
            else:
                low = mid
        return r, model, cert
    raise Invalid("missing tree certificate")


def _freeze_labels(mu, labels):
    """Materialize and validate a nonempty target set of in-range labels."""
    if isinstance(labels, (str, bytes)):
        raise TypeError("labels must be an iterable of integer monoid elements")
    # Validate before deduplication: 1, True and 1.0 compare equal in Python.
    size = len(mu.mul)
    target = set()
    for m in labels:
        require(type(m) is int and 0 <= m < size, "invalid target label")
        target.add(m)
    require(target, "labels must be nonempty")
    return frozenset(target)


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
    require(basis in ("ST", "DD") and type(n) is int and n > 0,
            "negative search requires a positive integer level")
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
    labels = _freeze_labels(mu, labels)
    validate_problem(mu, basis, n, labels)
    if type(answer.pointlike) is not bool:
        return False
    if n == 0:
        return answer.pointlike == (basis == "ST" or len({bool(mu.alph[x]) for x in labels}) == 1)
    if answer.pointlike:
        return answer.proof is not None and Checker(mu, basis, n, answer.proof).check(labels)
    return (type(answer.rank) is int and answer.rank >= 0 and type(answer.depth) is int
            and 1 <= answer.depth <= n
            and separated(mu, basis, answer.depth, answer.rank, labels))


def validate_problem(mu, basis, n, labels):
    mu.validate()
    require(basis in ("ST", "DD") and type(n) is int and n >= 0, "bad level")
    require(labels and labels <= set(range(len(mu.mul))), "invalid target set")


def pointlike(mu, basis, n, labels, proposal=None):
    """Decide a single nonempty set. Keep a certificate or the separating rank."""
    labels = _freeze_labels(mu, labels)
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
    def try_short(constructor, *args):
        try:
            candidate = constructor(*args)
            if candidate is not None:
                return checked(candidate)
        except Invalid:
            # The two exhaustive searches do not depend on these shortcuts.
            return None
        return None

    answer = try_short(elementary_proof, mu, n, labels)
    if answer is not None:
        return answer

    # Give simple obstructions a head start. Continue the same generator.
    neg = negative(mu, basis, n, labels)
    for _ in range(256):
        try:
            next(neg)
        except StopIteration as end:
            return Answer(False, depth=end.value[0], rank=end.value[1])

    answer = try_short(context_proof, mu, n, labels)
    if answer is not None:
        return answer
    if n == 1 and basis == "ST":
        answer = try_short(scattered_proof, mu, labels)
        if answer is not None:
            return answer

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
                                       [DFA.from_dict(x) for x in _array(d["against"])])}
    return {"member": member(basis, n, language)}


# Aperiodic examples (Appendix D)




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
        m, h, allow = _array(x)
        return Node(m, tuple(_array(h)), tuple(_index_set(a) for a in _array(allow)))

    def rule(r):
        require(_array(r), "empty rule")
        if r[0] == "ins":
            require(len(r) == 4, "bad insertion fields")
            return r[0], r[1], r[2], _index_set(r[3])
        return tuple(r)

    def row(x):
        root, justification = _array(x)
        return Row(node(root), rule(justification))

    return Certificate(tuple(node(x) for x in _array(raw["states"])),
                       tuple(row(x) for x in _array(raw["rows"])), raw["query"])


def setup(problem):
    base, n = problem["basis"], problem["level"]
    require(base in ("ST", "DD") and type(n) is int and n >= 0, "invalid hierarchy")
    inputs = [DFA.from_dict(problem["language"])]
    if "against" in problem:
        inputs.extend(DFA.from_dict(d) for d in _array(problem["against"]))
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
        for test in tests:
            d, r = _array(test)
            require(type(d) is int and 0 <= d <= n and type(r) is int and r >= 0,
                    "out of range test")
        for labels in choices(regions):
            require(any(separated(mu, base, d, r, labels) for d, r in tests),
                    "some choice is not excluded by the tests")
    else:
        labels = _freeze_labels(mu, _array(bundle["labels"]))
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
    if args.op in ("check", "prove"):
        try:
            data = json.load(args.file)
        finally:
            if args.file is not sys.stdin:
                args.file.close()
    if args.op == "check":
        result = recheck(data)
        print(json.dumps(dict(verified=True, result=result)))
        return
    if args.op == "prove":
        bundle = prove(data)
    else:
        bundle = layer_bundle(args.level, args.base)
    recheck(bundle)
    print(json.dumps(bundle, separators=(",", ":")))


# Exhaustion of finite images and witness bounds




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


# Finite tests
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
    def test_rejected_shortcut_resumes_search(self):
        from unittest.mock import patch
        mu, _ = recognize([ONE])
        shortcut = elementary_proof(mu, 1, {1})
        with self.assertRaises(Invalid):
            pointlike(mu, "ST", 1, [1, 2], proposal=shortcut)
        with patch.object(sys.modules[__name__], "elementary_proof", return_value=shortcut):
            answer = pointlike(mu, "ST", 1, iter([1, 2]))
        self.assertEqual(answer, Answer(False, rank=2, depth=1))
        self.assertTrue(check_answer(mu, "ST", 1, [1, 2], answer))

    def test_evidence_types_before_deduplication(self):
        # A valid certificate for one label must not validate a malformed
        # label list just because two different Python types compare equal.
        cert = elementary_proof(MU, 1, {1})
        self.assertTrue(check(MU, "ST", 1, cert, iter([1, 1])))
        dfa = dict(transitions=[[1], [0]], start=0, final=[1])
        problem = dict(basis="ST", level=1, language=dfa, against=[dfa])
        bundle = counterexample(problem, "coverable", {1}, None)
        self.assertEqual(recheck(bundle), {"coverable": False})
        for empty in ("", {}):
            with self.assertRaises(Invalid):
                DFA.from_dict(dict(dfa, final=empty))
            raw = encode(cert)
            raw["states"][0][2][0] = empty
            with self.assertRaises(Invalid):
                decode(raw)
        for alias in (True, 1.0):
            for labels in ([1, alias], [alias, 1]):
                with self.assertRaises(Invalid):
                    DFA.from_dict(dict(dfa, final=labels))
                with self.assertRaises(Invalid):
                    DFA.from_dict(dict(dfa, start=alias)).validate()
                with self.assertRaises(Invalid):
                    DFA.from_dict(dict(dfa, transitions=[[alias], [0]])).validate()
                raw = encode(cert)
                raw["states"][0][2][0] = labels
                with self.assertRaises(Invalid):
                    decode(raw)
                raw = encode(cert)
                raw["rows"][-1][1] = ["ins", 0, 1, labels]
                with self.assertRaises(Invalid):
                    decode(raw)
                with self.assertRaises(Invalid):
                    check(MU, "ST", 1, cert, iter(labels))
                with self.assertRaises(Invalid):
                    check_answer(MU, "ST", 1, iter(labels), Answer(True, proof=cert))
                with self.assertRaises(Invalid):
                    recheck(dict(bundle, labels=labels))
        with self.assertRaises(Invalid):
            next(negative(MU, "ST", 0, [1]))
        self.assertFalse(check_answer(MU, "ST", 0, [1], Answer(1)))
        self.assertFalse(check_answer(MU, "ST", 1, [0, 1], Answer(False, 1, True)))

    def test_small_uniform_bound(self):
        self.assertEqual(witness_bound(1, 2, 3)["sufficient_round"], 0)
        self.assertEqual(witness_bound(0, 0, 1)["sufficient_round"], 0)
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


class TreeModelTests(unittest.TestCase):
    @staticmethod
    def unary(basis, n):
        # One possible word for the empty label and one for the nonempty
        # label suffice here. At ST index 1 the former can grow to either.
        mu, _ = recognize([DFA(((0,),), 0, frozenset())])

        def node(x, incoming):
            def starts(i):
                if i < incoming:
                    return frozenset()
                options = (0, 1) if i == 1 and x == 0 and basis == "ST" else (x,)
                return frozenset(2 * (i - 1) + y for y in options)
            return Node(x, (0,) * (n - incoming), tuple(starts(i) for i in range(1, n + 1)))

        states = tuple(node(x, i) for i in range(1, n + 1) for x in (0, 1))
        rows = tuple(Row(node(x, 0), ("atom", x - 1)) for x in (0, 1))
        return mu, Certificate(states, rows, 0)

    def test_minimum_and_agreement(self):
        for basis in ("ST", "DD"):
            mu, c = self.unary(basis, 2)
            r, model, _ = tree_model(mu, basis, 2, (2, c))
            self.assertEqual(r, int(basis == "ST"))
            self.assertEqual(model.realizes([0, 0, 1], [(0, 2, True), (1, 1, False)]),
                             basis == "ST")
            self.assertFalse(model.realizes([0, 1], [(0, 1, True)]))
            self.assertFalse(model.realizes([0, 1], [(0, 2, False)]))
            self.assertTrue(model.realizes([1, 1, 1], [(0, 1, True), (0, 2, True)]))
            with self.assertRaisesRegex(Invalid, "misses"):
                tree_model(mu, basis, 2, (r, replace(c, rows=c.rows[1:])))
        mu, c = self.unary("ST", 2)
        with self.assertRaisesRegex(Invalid, "misses"):
            tree_model(mu, "ST", 2, (0, c))
        with self.assertRaisesRegex(Invalid, "nonconstant"):
            tree_model(mu, "DD", 2, (0, c))

    def test_empty_alphabet_search(self):
        mu, _ = recognize([DFA(((),), 0, frozenset())])
        for basis in ("ST", "DD"):
            r, model, cert = tree_model(mu, basis, 1)
            self.assertEqual(r, 0)
            self.assertEqual(tree_model(mu, basis, 1, (r, cert))[1], model)
            self.assertTrue(model.realizes([0, 0], [(0, 1, True)]))

    def test_unary_thresholds(self):
        # Section 9.6. Check both sides of the sharp threshold, without
        # asking the general search to discover the supporting lists.
        for s, period in product(range(1, 5), range(1, 4)):
            m = s + period
            rows = tuple((x + 1 if x + 1 < m else s,) for x in range(m))
            mu, _ = recognize([DFA(rows, 0, frozenset())])
            self.assertEqual(len(mu.mul), m)
            for basis, r in (("ST", s), ("DD", s - 1)):
                exact = _approximation(mu, basis, 2, r)
                for x, y in product(range(m), repeat=2):
                    u, w = min(x, s), min(y, s)
                    self.assertEqual(exact.realizes([x, y], [(0, 1, False)]),
                                     (u <= w if basis == "ST" else u == w))
                    self.assertEqual(exact.realizes([x, y], [(0, 1, True)]), u == w)
                    self.assertEqual(exact.realizes([x, y], [(0, 2, False)]), u == w)
                self.assertTrue(exact.realizes(range(s, m), [(0, 2, True)] * (period - 1)))
                if r:
                    smaller = _approximation(mu, basis, 2, r - 1)
                    self.assertTrue(smaller.realizes([s - 1, s], [(0, 1, basis == "ST")]))

    def test_one_point_must_serve_both_children(self):
        le = tuple(map(frozenset, ((0, 2), (1, 3), (2,), (3,))))
        model = TreeModel((0, 0, 1, 2), (le,))
        for child in (1, 2):
            self.assertTrue(model.realizes([0, child], [(0, 1, False)]))
        self.assertFalse(model.realizes([0, 1, 2], [(0, 1, False)] * 2))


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

    def test_empty_containers_are_not_empty_arrays(self):
        dfa = dict(transitions=[[]], start=0, final=[0])
        for malformed in ("", {}):
            with self.assertRaises(Invalid):
                DFA.from_dict(dict(dfa, transitions=[malformed]))
            p = dict(basis="DD", level=0, language=dfa, against=malformed)
            for run in (prove, solve):
                with self.assertRaises(Invalid):
                    run(p)
            with self.assertRaises(Invalid):
                recheck(dict(problem=p, result={"coverable": False}, labels=[0]))
            raw = encode(elementary_proof(MU, 1, {0}))
            raw["states"][0][1] = malformed
            with self.assertRaises(Invalid):
                decode(raw)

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
        # On a unary alphabet, labels 1 and 2 stand for length one and
        # length at least two. DD can isolate one letter at rank one.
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
        # ST needs two markers. At depth one the next attempt is rank two.
        self.assertFalse(separated(mu_one, "ST", 1, 1, iter([1, 2])))
        self.assertTrue(separated(mu_one, "ST", 1, 2, iter([1, 2])))
        gen = negative(mu_one, "ST", 1, iter([1, 2, 1]))
        for _ in range(16):
            try:
                next(gen)
            except StopIteration as stop:
                self.assertEqual(stop.value, (1, 2))
                break
        else:
            self.fail("expected a rank-two obstruction")
        for invalid in (True, 1.0):
            with self.assertRaises(Invalid):
                separated(mu_one, "ST", 1, 1, iter([1, invalid]))
            with self.assertRaises(Invalid):
                pointlike(mu_one, "ST", 0, iter([1, invalid]))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] in ("check", "prove", "layers"):
        try:
            main()
        except (ValueError, KeyError, IndexError, TypeError, AttributeError) as exc:
            sys.exit("Rejected: {}".format(exc))
    else:
        unittest.main(verbosity=2)

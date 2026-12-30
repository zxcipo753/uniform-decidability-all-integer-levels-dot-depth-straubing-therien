# Uniform Decidability of All Integer Levels of the Dot-Depth and Straubing–Thérien Hierarchies

Qian Peng and Peiwei Wu · December 29, 2026

Correspondence to Qian Peng at [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

[Manuscript](main.tex) · [Python implementation](verify.py) · [Formal proofs](DotDepthStraubingTherien-lean4-e2e.tar.gz) · [Citation](CITATION.cff)

The algorithm takes an integer level, a choice of hierarchy, and automata for a language and a finite list of languages to avoid. It decides whether finitely many languages at that level cover the first language while each misses at least one language on the list. A single avoidance language gives separation. Taking the complement of the input language as the avoidance language gives membership.

At level zero, ST has one class and DD distinguishes the empty word from nonempty words. Section 1 also treats the alternative finite/cofinite convention for dot-depth. The code implements the two finite bases. At positive integer levels the two dot-depth conventions agree.

Section 9.5 extends the mathematical construction to any input finite quotient-closed Boolean basis. Section 9.6 computes a single family of tests for all finite trees of comparisons at one positive index, allowing the root class to vary. For Straubing–Thérien this gives an automaton for the language of chains of all lengths.

## Lean 4 companion

The companion proves the main theorem for complete deterministic finite automata, including the empty alphabet and the empty list of languages to avoid. For either basis and every integer level, `cover_correct`, `separate_correct` and `member_correct` give the precise conditions under which the three terminating procedures return true. The proof gives no running-time bound.

The [archived project](https://doi.org/10.5281/zenodo.25767332) also proves all fourteen numbered statements from Proposition 3.1 through Theorem C.1. These statements and the main theorem have unchanged text. In Theorem C.1 the exclusion at the original width holds for every choice of the new grades. One extra vertex suffices at the original idempotent. Proposition A.4 uses a common cutoff and a different counting bound in the formal proof.

The separate evaluations in `Examples.lean` use one-state automata over the empty alphabet. The Python implementation and unnumbered arguments, including the padding reduction, the sharper stage and width bounds, Sections 9.5 and 9.6, the particular estimate (A6) and the examples in Appendix D, lie outside the formal scope.

### Inspect the proofs

Extract the package into a fresh directory beside the manuscript. The outer index binds the current files to the unchanged theorem statements. The directory `archive` retains the sources, kernel export, manifests, logs and original evidence checker from the published project. That checker uses the source hashes of the archived editions. See the extracted `README.md` for the corresponding historical input and `SCOPE.md` for the current statement locations.

```sh
shasum -a 256 -c SHA256SUMS.txt
mkdir LEAN_BUNDLE
tar -xzf DotDepthStraubingTherien-lean4-e2e.tar.gz -C LEAN_BUNDLE
shasum -a 256 -c LEAN_BUNDLE/manuscript.sha256
( cd LEAN_BUNDLE && shasum -a 256 -c SHA256SUMS )
( cd LEAN_BUNDLE/archive && shasum -a 256 -c SHA256SUMS )
```

## Reproduce the Python checks and build the paper

The program uses Python 3.8 or later and the standard library. It implements covering, separation and membership for the two classical bases at integer levels. The second command builds the paper with Tectonic and previously cached TeX resources.

```sh
python3 -B -W error verify.py
SOURCE_DATE_EPOCH=1798516800 tectonic --only-cached -Z deterministic-mode main.tex
```

The tests exercise the proof rules, regrading, path queries, signature automata, searches and evidence checks. They follow a one-shot iterator across successive marker bounds, reject malformed labels before deduplication and compare the eight-state example in Appendix D with its stored certificate. When an automatic shortcut is rejected, the search continues. Passing an explicit `proposal` to `pointlike` at a positive level asks for a direct check and an invalid certificate raises `Invalid`.

## Check the level-five example

To check the stored witness directly, run the following command in the directory containing `verify.py`.

```sh
python3 -B -c 'import json, verify as v; print(v.recheck(json.loads(v.EXAMPLES["layers-dd5.evidence.json"])))'
```

The result is `{'member': False}`. Labels 2776 and 2778 differ on acceptance. Their joint certificate has 72 rows and 132 grammar states. The query uses row 67, counting from zero. Removing the final four rows causes its joint side condition to fail.

To construct a fresh witness and check it through the JSON interface, run

```sh
python3 -B verify.py layers 5 DD | python3 -B verify.py check -
```

The example uses a constructed certificate. The tests do not require the general enumeration to rediscover it.

## Supply an automaton

The command `python3 -B verify.py prove input.json` returns a verdict and evidence. Pass that output to `python3 -B verify.py check -` to recheck it. The following example asks whether words beginning with the first letter belong to ST level two.

```json
{
  "basis": "ST",
  "level": 2,
  "language": {
    "transitions": [[1, 2], [1, 1], [2, 2]],
    "start": 0,
    "final": [1]
  }
}
```

Rows are states and columns are letters, both numbered from zero. Use a complete table with equally long rows. Add an `against` array of automata on the same alphabet for covering. An empty array asks whether the input language is empty.

The functions `pointlike`, `coverable` and `member` implement the decision procedures. The proof of termination is in Sections 1–9. Section 10 derives a computable witness bound by exhaustive search. The finite tests cannot establish the compactness or uniformity arguments. The paper gives no elementary or primitive-recursive running-time estimate, and large inputs may exhaust time or memory.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.

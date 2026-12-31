# Uniform Decidability of All Integer Levels of the Dot-Depth and Straubing–Thérien Hierarchies

Qian Peng and Peiwei Wu · December 29, 2026

Correspondence to Qian Peng at [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

[Manuscript](main.tex) · [Python implementation](verify.py) · [Formal proofs](DotDepthStraubingTherien-lean4-e2e.tar.gz) · [Citation](CITATION.cff)

The algorithm takes an integer level, a choice of hierarchy, and automata for a language and a finite list of languages to avoid. It decides whether finitely many languages at that level cover the first language while each misses at least one language on the list. A single avoidance language gives separation. Taking the complement of the input language as the avoidance language gives membership.

At level zero, ST has one class and DD distinguishes the empty word from nonempty words. Section 1 also treats the alternative finite/cofinite convention for dot-depth. The code implements the two finite bases. At positive integer levels the two dot-depth conventions agree.

Section 9.5 extends the construction to any input finite quotient-closed Boolean basis. In Section 9.6, fix a finite labeling morphism and a positive upper index. One finite model then answers every finite rooted tree query with that labeling. Each edge asks for an outward comparison or an agreement at its own positive index, up to the bound. A single word must serve all edges at each vertex. The root label is specified and its class is free. For Straubing–Thérien this yields an automaton for chains of all lengths.

### Changes in 1.2.2

Version `1.2.2` (preserving the original first-release date December 29, 2026) streamlines the core proof presentation (extracting the finite-saturation induction principle, unifying grade-threshold transfers, and clarifying the complexity strata) while leaving every formal theorem statement, `verify.py`, and the archived Lean 4 proof kernel unchanged; the outer index of `DotDepthStraubingTherien-lean4-e2e.tar.gz` has been refreshed to match the current line numbers and manuscript digest.

### Changes in 1.2.1

Version `1.2.1` (preserving the original first-release date December 29, 2026) polishes the exposition and refines bibliographic citations while leaving every theorem statement, proof, and the archived Lean 4 project unchanged; the outer index of `DotDepthStraubingTherien-lean4-e2e.tar.gz` has been refreshed to match the current line numbers and manuscript digest.

### Changes in 1.2.0

The single-index result of [1.1.0](https://doi.org/10.5281/zenodo.25776841) now covers mixed indices and agreement edges. The new algorithm computes the least common marker bound for the canonical families. For a unary labeling morphism with preperiod `s`, the bound is `s` over ST and `max(0, s-1)` over DD, independently of the period. Truncated length attains the worst case at each image size. Section 1.2 gives a sharp level-one padding threshold equal to the maximum marker count at that level. The same padding works at higher levels independently of their marker counts. The proof of the stage estimate now counts corrections directly. The JSON reader checks array fields even when they are empty.

Two related papers explain the overlap. The [group-basis paper](https://doi.org/10.5281/zenodo.25776891) also reaches the finite-basis covering result by adjoining a finite quotient to the trivial group basis. The [infinite-word paper](https://doi.org/10.5281/zenodo.25778613) uses a common certificate for arbitrary normalized trees of positive comparisons over ST. Both use earlier work in this paper. The present proof is self-contained with respect to those papers.

## Lean 4 companion

The companion proves the main theorem for complete deterministic finite automata, including the empty alphabet and the empty list of languages to avoid. For either basis and every integer level, `cover_correct`, `separate_correct` and `member_correct` give the precise conditions under which the three terminating procedures return true. The proof gives no running-time bound.

The [archived project](https://doi.org/10.5281/zenodo.25767332) also proves all fourteen numbered statements from Proposition 3.1 through Theorem C.1. These statements and the main theorem have unchanged text. In Theorem C.1 the exclusion at the original width holds for every choice of the new grades. One extra vertex suffices at the original idempotent. Proposition A.4 uses a common cutoff and a different counting bound in the formal proof.

The separate evaluations in `Examples.lean` use one-state automata over the empty alphabet. The Python implementation and unnumbered arguments, including the padding reduction, the sharper stage and width bounds, Sections 9.5 and 9.6, the particular estimate (A6) and the examples in Appendix D, lie outside the formal scope.

### Inspect the proofs

Extract the package into a fresh directory beside the manuscript. The outer index binds the current files to the unchanged theorem statements. The directory `archive` contains the unchanged Lean sources and kernel export, the two sets of recorded proof checks and instructions for rebuilding. The outer index also records a fresh Nanoda replay of the export. The extracted `README.md` describes the provenance of the records and the scope of `check.py`. See `SCOPE.md` for current statement locations.

```sh
shasum -a 256 -c SHA256SUMS.txt
mkdir LEAN_BUNDLE
tar -xzf DotDepthStraubingTherien-lean4-e2e.tar.gz -C LEAN_BUNDLE
shasum -a 256 -c LEAN_BUNDLE/manuscript.sha256
( cd LEAN_BUNDLE && shasum -a 256 -c SHA256SUMS )
( cd LEAN_BUNDLE/archive && shasum -a 256 -c SHA256SUMS )
python3 -I -B -W error LEAN_BUNDLE/check.py .
```

## Reproduce the Python checks and build the paper

The program uses Python 3.8 or later and the standard library. It implements covering, separation and membership for the two classical bases at integer levels. The second command builds the paper with Tectonic and previously cached TeX resources.

```sh
python3 -B -W error verify.py
SOURCE_DATE_EPOCH=1798516800 tectonic --only-cached -Z deterministic-mode main.tex
```

The tests exercise the proof rules, regrading, path queries, signature automata, searches and evidence checks. They follow a one-shot iterator across successive marker bounds, reject malformed labels before deduplication and compare the eight-state example in Appendix D with its stored certificate. When an automatic shortcut is rejected, the search continues. Passing an explicit `proposal` to `pointlike` at a positive level asks for a direct check and an invalid certificate raises `Invalid`.

## Query a finite tree model

For the two classical bases, pass the image returned by `recognize` to `tree_model`. The minimum is for this image, including its letter sets. A small example uses the empty alphabet.

```python
import verify as v

mu, _ = v.recognize([v.DFA(((),), 0, frozenset())])
r, model, certificate = v.tree_model(mu, "ST", 1)
assert r == 0
assert model.realizes([0, 0], [(0, 1, True)])
```

Supply the labels in vertex order, starting at the root. Each later vertex has one triple `(parent, index, agree)`. Parents have smaller vertex numbers, starting at zero. Use `True` for agreement and `False` for a comparison from the parent. Indices may decrease along a path. To recheck a model, pass `proposal=(r, certificate)` to `tree_model`. The checker verifies the rules and tests inclusion for all normalized positive trees. It ignores the path-query field. Exhaustive discovery can be costly even for small inputs.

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

Rows are states and columns are letters, both numbered from zero. Use a complete table with equally long rows. Add an `against` array of automata on the same alphabet for covering. An empty array asks whether the input language is empty. Use JSON arrays for the table, its rows, final states and the avoidance list. An empty object or string is invalid in each of these fields.

The functions `pointlike`, `coverable` and `member` implement the decision procedures. The proof of termination is in Sections 1–9. Section 10 derives a computable witness bound by exhaustive search. The finite tests cannot establish the compactness or uniformity arguments. The paper gives no elementary or primitive-recursive running-time estimate, and large inputs may exhaust time or memory.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.

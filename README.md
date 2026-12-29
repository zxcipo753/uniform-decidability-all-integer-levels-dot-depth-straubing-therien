# Uniform Decidability of All Integer Levels of the Dot-Depth and Straubing–Thérien Hierarchies

Qian Peng and Peiwei Wu · December 29, 2026 · v1.0.4

[Paper](main.pdf) · [LaTeX source](main.tex) · [Verifier](verify.py) · [Citation](CITATION.cff)

The algorithm takes an integer level, a choice of hierarchy, and automata for a language and a finite list of languages to avoid. It decides whether finitely many languages at that level cover the first language while each misses at least one language on the list. A single avoidance language gives separation. Taking the complement of the input language as the avoidance language gives membership.

At level zero, ST has one class and DD distinguishes the empty word from nonempty words. Section 1 also treats the alternative finite/cofinite convention for dot-depth. The code implements the two finite bases. At positive integer levels the two dot-depth conventions agree.

## Lean 4 companion

The companion proves the main theorem for complete deterministic finite automata, including the empty alphabet and the empty list of languages to avoid. For either basis and every integer level, `cover_correct`, `separate_correct` and `member_correct` give the precise conditions under which the three terminating procedures return true. The proof gives no running-time bound.

The proofs cover all fourteen numbered results from Proposition 3.1 through Theorem C.1. At the original width in Theorem C.1 the exclusion holds for every choice of the new grades. One extra vertex suffices at the original idempotent. The evaluations in `Examples.lean` use one-state automata over the empty alphabet. The Python implementation, expository remarks and unnumbered examples in Appendix D are separate from these proofs.

### Check the archived evidence offline

Place `DotDepthStraubingTherien-lean4-e2e-v104.tar.gz` beside `main.tex` and `verify.py`. Use a fresh directory, Python 3.8 or later and XZ Utils. The archive contains the project files at its root.

```sh
mkdir LEAN_BUNDLE
tar -xzf DotDepthStraubingTherien-lean4-e2e-v104.tar.gz -C LEAN_BUNDLE
( cd LEAN_BUNDLE && shasum -a 256 -c SHA256SUMS && python3 -I -B verify_evidence.py ../main.tex )
```

The verifier checks the saved build records, declarations, references and statement map against the supplied source. The companion README explains how to repeat the builds separately.

## Reproduce the Python checks and rebuild the paper

Use Python 3.8 or later. The verifier uses only the standard library and runs from a single file. Check the distributed files before rebuilding. The optional last command requires Tectonic with the TeX resources already cached.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -B verify.py
SOURCE_DATE_EPOCH=1798516800 tectonic --only-cached -Z deterministic-mode main.tex
```

The tests exercise the finite proof rules, regrading, path queries, signature automata, searches and evidence checks. They include a regression for one-shot iterators and compare the eight-state example in Appendix D with its stored certificate. The source assembly test uses a frozen text fixture and the digest of the original numbered sections. The package checksums cover the typeset manuscript and its LaTeX source.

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

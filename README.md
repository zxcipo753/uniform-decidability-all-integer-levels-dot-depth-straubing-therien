# Uniform Decidability of All Integer Levels of the Dot-Depth and Straubing–Thérien Hierarchies

Standalone Lean 4 formalization prepared for Palomar submission.

- **Preprint (Zenodo Concept DOI)**: https://doi.org/10.5281/zenodo.25756216
- **Latest Manuscript Deposit**: https://doi.org/10.5281/zenodo.25828925 (v1.2.2, 29 December 2026)
- **Authors**: Qian Peng ([ORCID: 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu
- **Correspondence**: `qianpeng@student.unimelb.edu.au`
- **Repository**: https://github.com/zxcipo753/uniform-decidability-all-integer-levels-dot-depth-straubing-therien

## Mathematical Scope Summary

Selected profinite-tree-WQO results, all-level existential semidecision (`Covering.Free.Machine.uniform_search`), and level-zero decision (`Covering.Free.Machine.zero_correct`) for the Straubing-Therien (`st`) and dot-depth (`dd`) hierarchies, together with stage stabilization (`heightJ univ`), presentation-language inclusion, rooted excluded-pattern vertex bounds, `safe -> change` grade monotonicity, and `P_{j+1} \ B_j` DFA witnesses (`j = n + 1 >= 2`). Full total-decision proofs reside in `Covering/` and `CoveringSolution.lean`.

## Structure

- `Covering/` and `Covering.lean`: Lean 4 proof development in this repository (`Lean 4.35.0`, pinned `mathlib4`).
- `CoveringChallenge.lean`: standalone theorem/definition interface importing Mathlib only and declaring `CoveringChallenge` targets (`sorry`-stubbed for `lake comparator`).
- `CoveringSolution.lean`: solution module re-exporting `Covering`.
- `comparator.json`: machine comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `formalization.yaml`: structured metadata, scope boundaries, and known gaps (Palomar schema v0.4 profile preserving author ORCID fields and `background` source relations).

## Exported Challenge Targets (15)

- `Covering.Free.Machine.uniform_search`: All-level existential semidecision equivalence `(exists n, trial ... n = true) <-> coversWords ...` without a uniform negative stopping rule.
- `Covering.Free.Machine.zero_correct`: Total level-zero covering decision `baseDecision b D E = true <-> coversWords (hierarchy b A 0) ...`.
- `Covering.Free.all_powers`: Profinite factorial-limit equation `(positive b A n).compare.rel (e*w) (e*v*e)`.
- `Covering.Free.insertion_law`: Idempotent factorial limit insertion law for all `prior b A n`-below words.
- `Covering.Free.Input.all_cover`: Negated simultaneous-choice finite-monoid word-cover criterion at level `n + 1`.
- `Covering.Free.Input.all_chains`: Pointlike chain characterization over finite lists (with `U = empty` convention noted in scope).
- `Covering.Free.finite_enlargement`: Theorem 4.1 part 1: closed-fiber saturated stage stabilization in `heightJ univ <= Nat.card D` steps.
- `Covering.Free.ordered_enlargement`: Theorem 4.1 part 2: ordered auxiliary-monoid stabilization bound depending only on `heightJ univ`.
- `Covering.Presentation.inclusion`: Theorem A.2: presentation-language inclusion equivalence via weak label-preserving maps.
- `Covering.Representatives.compact_representatives`: Proposition 8.1: compact Hausdorff finite open-cover tree representatives.
- `Covering.Cyclic.safe_change`: Partial Theorem 8.2: `safe -> change` grade-change implication on cyclic request trees.
- `Covering.Rooted.finite_basis`: Theorem B.1 part 1: finite forbidden-pattern basis over finite label types.
- `Covering.Rooted.specified_root`: Theorem B.1 part 2: exact root class, downset, and `<= 2^(2^(piecesOf B).ncard)` vertex bound.
- `Covering.Tree.finite_basis`: Coinitial finite-basis tree WQO consequence (`∃ B finite ⊆ S` coinitial for `weaker`).
- `Covering.Free.Alt.sharp_language`: Partial Theorem C.1: DFA witness (`j + 4` letters, `2j + 2` states) in `P_{j+1} \ B_j` for `j = n + 1 >= 2`.

## Alignment & Exclusions

The 15 targets represent Theorems 4.1, A.2, B.1, Proposition 8.1, partial Theorems 8.2 (`safe_change`, omitting `safe_transfer`) and C.1 (`Alt.sharp_language` for `P_{j+1} \ B_j`, omitting prescribed-class obstructions, exact width transitions, aperiodicity, and alternation upper bounds), all-level semidecision (`uniform_search`), and level-zero decision (`zero_correct`). Total negative decision procedures (`CyclicMain.lean`, `CyclicDecision.lean`, `Decision.lean`), Propositions 3.1/6.1, Theorems 7.1/9.1/A.1/A.3/A.4/B.2, `Free.Input.realization`, `Machine.third_correct`, `Free.test_trace`, and unnumbered bounds reside in `Covering/` and `CoveringSolution.lean` (`Lean 4.35.0`, pinned `mathlib4`). Note `v1.2.2` issued date is 29 December 2026 (deposited 31 December 2026) and cites companion Lean 4 archive `doi:10.5281/zenodo.25767332`.

## License

This Lean 4 repository branch is licensed under the [MIT License](LICENSE). The companion Zenodo manuscript and bundled upstream `main.tex` remain under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).

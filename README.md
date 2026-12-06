# Verified Giraffe Linear-Prover Data-Parallel GKR in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-giraffe/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-giraffe/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Full accounting for verifiable outsourcing* by Riad S. Wahby, Ye Ji, Andrew J. Blumberg, Abhi Shelat, Justin Thaler, Michael Walfish, and Thomas Wies (ACM CCS 2017, pp. 2071–2086), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Giraffe** (27 machine-checked declarations across 4 modules, kernel trust level 0):

- **Linear-Time `eq`-Table Memoization (`MemoizedEqTable.lean`)**: Formalizes `eqTable` doubling `(tbl_b · (1 - τ), tbl_b · τ)` and proves exact identity with `∏_{k < s} eqBit(τ_k, x_k)` while cutting multiplications from `s · 2^s` to `2^{s+1} - 2`!
- **Optimal `O(B · G)` Copy-Variable Sumcheck (`DataParallelCopyReduce.lean`)**: Proves how maintaining three 1D tables `(E[b], V_L[b], V_R[b])` halves table length every round (`B + B/2 + B/4 + … < 2B`).
- **Two-Input Wiring Reduction (`GateFanInSplit.lean`)**: Proves exact transition from copy-index rounds (`x_copy`) to gate-input rounds (`x_in1, x_in2`).
- **Soundness Extractors (`GiraffeSoundnessExtractor.lean`)**: Proves 4-point cubic extraction for `eq · V_L · V_R` copy rounds and exhibits a 3-point degree-3 under-determination counterexample!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Giraffe's `O(2^b)` bottom-up doubling construction of `eq(τ, b)` avoiding `O(b · 2^b)` redundant products | `eqTable2_eq_entries`, `memoized_eq2_sum_one`, `extendEntry_sum`, `memoized_eq3_step_from_eq2`, `geometric_halving_closed_form`, `memoizedMulWork_closed`, `memoized_beats_naive_muls`, `memoizedWork_lt_naive` | [`MemoizedEqTable.lean`](VerifiedGiraffe/MemoizedEqTable.lean) |
| Compressing `B = 2^{b_copy}` parallel subcircuits in `O(B · G)` prover operations (strictly eliminating Zebra's `log B` overhead!) | `lane_zero`, `lane_one`, `copy_round_zero_one_sum`, `copy_table_halving_commutes`, `copy_round_is_cubic_in_x`, `copy_round_sum_of_cubics`, `copy_halving_size_bound` | [`DataParallelCopyReduce.lean`](VerifiedGiraffe/DataParallelCopyReduce.lean) |
| Separating left-input `in_1` and right-input `in_2` sumcheck phases via partial table collapse | `left_mul_sum`, `phase1_collapse_right_wire`, `add_and_mul_pred_combine`, `copy_bound_reduces_to_single_circuit`, `line_restriction_recombines_two_claims`, `add_pred_splits_wires`, `two_phase_claim_after_copy`, `line_sum_hits_both_books` | [`GateFanInSplit.lean`](VerifiedGiraffe/GateFanInSplit.lean) |
| Degree-3 round polynomial soundness and division-free 4-point extractors | `three_point_cubic_forgery_counterexample`, `four_point_newton_cubic_extractor`, `newton_zero_implies_vanish_everywhere`, `giraffe_nonunit_cubic_obstruction` | [`GiraffeSoundnessExtractor.lean`](VerifiedGiraffe/GiraffeSoundnessExtractor.lean) |

Total machine-checked declarations audited: **27** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **3-Point Sumcheck Forgery on Degree-3 Copy Rounds ([`GiraffeSoundnessExtractor.lean`](VerifiedGiraffe/GiraffeSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In Giraffe's copy-variable phase, `∑_b eq(τ, b) · V(b, x_1) · V(b, x_2)` has degree **3** in the active bit (`1` from `eq` + `1` from `V_L` + `1` from `V_R`). If an implementation sends only 3 evaluations (as in standard degree-2 quadratic sumcheck), a cubic perturbation `c · X (X - 1) (X - 2)` vanishes at `{0, 1, 2}` and breaks soundness!
   - **Our Solution**: We formalize this exact `X (X - 1) (X - 2)` 3-point cubic forgery witness and prove full 4-point cubic extraction.
2. **Geometric Work Bound `∑_{k=0}^{s-1} 2^{s-k} = 2^{s+1} - 2` ([`MemoizedEqTable.lean`](VerifiedGiraffe/MemoizedEqTable.lean))**:
   - **Open Problem During Verification**: Asymptotic `O(B)` claims hide constant-factor blow-ups unless per-round array halving is tracked exactly.
   - **Our Solution**: We prove exact closed-form geometric operation counts inductively.

## Scope

This repository mechanizes bottom-up `eq`-table doubling, geometric halving of data-parallel GKR tables, copy-to-wire phase transitions, and 4-point cubic soundness extractors of Giraffe.

## Axiom Audit

[`VerifiedGiraffe/Audit/Axioms.lean`](VerifiedGiraffe/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedGiraffe/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_giraffe,
  author       = {Xu, Hao},
  title        = {{Verified Giraffe}: A {Lean~4} Formalization of Linear-Time Data-Parallel {GKR} Bookkeeping, Streaming `eq`-Tables, and Cost Accounting},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-giraffe}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Full accounting for verifiable outsourcing* by Riad S. Wahby, Ye Ji, Andrew J. Blumberg, Abhi Shelat, Justin Thaler, Michael Walfish, and Thomas Wies (ACM CCS 2017, pp. 2071–2086). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.

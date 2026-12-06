import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
Giraffe (Wahby et al., ACM CCS 2017) halves a data-parallel copy layer in one round.
`2 * B` copies are indexed by `(bit, rest) : Bool × Fin B`. The verifier sends `x`
and replaces each pair by the affine combination `(1 - x) * ·₀ + x * ·₁` on the
three tables `E`, `VL`, and `VR`. The round check is cubic in `x`.
-/

namespace VerifiedGiraffe.DataParallelCopyReduce

open Finset BigOperators

variable {R : Type*} [CommRing R]

/-- Affine fold of one copy-bit at the verifier challenge `x`. -/
def lane (x a0 a1 : R) : R :=
  (1 - x) * a0 + x * a1

/-- Round polynomial: product of the three folded tables, summed over `Fin B`. -/
def copyRound {B : ℕ} (E VL VR : Bool × Fin B → R) (x : R) : R :=
  ∑ j : Fin B,
    lane x (E (false, j)) (E (true, j))
      * lane x (VL (false, j)) (VL (true, j))
      * lane x (VR (false, j)) (VR (true, j))

theorem lane_zero (a0 a1 : R) : lane 0 a0 a1 = a0 := by
  simp [lane]

theorem lane_one (a0 a1 : R) : lane 1 a0 a1 = a1 := by
  simp [lane]

/-- Endpoints `x = 0` and `x = 1` recover the two copy-bit products. -/
theorem copy_round_zero_one_sum {B : ℕ} (E VL VR : Bool × Fin B → R) :
    copyRound E VL VR 0 + copyRound E VL VR 1
      = ∑ j : Fin B,
          (E (false, j) * VL (false, j) * VR (false, j)
            + E (true, j) * VL (true, j) * VR (true, j)) := by
  simp only [copyRound, lane_zero, lane_one, ← sum_add_distrib]

/-- Fold one table at challenge `r` into a length-`B` array. -/
def foldTable {B : ℕ} (T : Bool × Fin B → R) (r : R) : Fin B → R :=
  fun j => lane r (T (false, j)) (T (true, j))

/-- Folding `E`, `VL`, and `VR` separately agrees with evaluating the round at `r`. -/
theorem copy_table_halving_commutes {B : ℕ}
    (E VL VR : Bool × Fin B → R) (r : R) :
    (∑ j : Fin B, foldTable E r j * foldTable VL r j * foldTable VR r j)
      = copyRound E VL VR r := by
  unfold copyRound foldTable
  rfl

/-- Constant term of one lane product. -/
def cubicC0 (e0 _e1 l0 _l1 r0 _r1 : R) : R :=
  e0 * l0 * r0

/-- Coefficient of `x` after expanding one lane product. -/
def cubicC1 (e0 e1 l0 l1 r0 r1 : R) : R :=
  e0 * l0 * (r1 - r0) + (e0 * (l1 - l0) + (e1 - e0) * l0) * r0

/-- Coefficient of `x ^ 2` after expanding one lane product. -/
def cubicC2 (e0 e1 l0 l1 r0 r1 : R) : R :=
  e0 * (l1 - l0) * (r1 - r0) + (e1 - e0) * l0 * (r1 - r0)
    + (e1 - e0) * (l1 - l0) * r0

/-- Coefficient of `x ^ 3` after expanding one lane product. -/
def cubicC3 (e0 e1 l0 l1 r0 r1 : R) : R :=
  (e1 - e0) * (l1 - l0) * (r1 - r0)

/-- One lane is the cubic `c0 + c1 x + c2 x² + c3 x³`. -/
theorem copy_round_is_cubic_in_x (e0 e1 l0 l1 r0 r1 x : R) :
    ((1 - x) * e0 + x * e1) * ((1 - x) * l0 + x * l1) * ((1 - x) * r0 + x * r1)
      = cubicC0 e0 e1 l0 l1 r0 r1
        + cubicC1 e0 e1 l0 l1 r0 r1 * x
        + cubicC2 e0 e1 l0 l1 r0 r1 * x ^ 2
        + cubicC3 e0 e1 l0 l1 r0 r1 * x ^ 3 := by
  simp only [cubicC0, cubicC1, cubicC2, cubicC3]
  ring

/-- The summed round polynomial is the sum of the per-lane cubics. -/
theorem copy_round_sum_of_cubics {B : ℕ} (E VL VR : Bool × Fin B → R) (x : R) :
    copyRound E VL VR x
      = ∑ j : Fin B,
          (cubicC0 (E (false, j)) (E (true, j))
              (VL (false, j)) (VL (true, j))
              (VR (false, j)) (VR (true, j))
            + cubicC1 (E (false, j)) (E (true, j))
                (VL (false, j)) (VL (true, j))
                (VR (false, j)) (VR (true, j)) * x
            + cubicC2 (E (false, j)) (E (true, j))
                (VL (false, j)) (VL (true, j))
                (VR (false, j)) (VR (true, j)) * x ^ 2
            + cubicC3 (E (false, j)) (E (true, j))
                (VL (false, j)) (VL (true, j))
                (VR (false, j)) (VR (true, j)) * x ^ 3) := by
  unfold copyRound lane
  refine sum_congr rfl ?_
  intro j _
  exact copy_round_is_cubic_in_x
    (E (false, j)) (E (true, j))
    (VL (false, j)) (VL (true, j))
    (VR (false, j)) (VR (true, j)) x

/-- One halving round strictly shrinks a nonempty copy block. -/
theorem copy_halving_size_bound (B : ℕ) (hB : B ≥ 1) : B < 2 * B := by
  omega

end VerifiedGiraffe.DataParallelCopyReduce

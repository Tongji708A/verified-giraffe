import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

/-!
Giraffe copy rounds are cubic in the verifier challenge. Three samples at
`{0, 1, 2}` do not pin a cubic: the Newton basis needs four points whose
consecutive differences are units. Over a ring with zero-divisors the same
four integer samples can vanish while the cubic is still nonzero.
-/

namespace VerifiedGiraffe.GiraffeSoundnessExtractor

/-- Cubic that vanishes on `{0, 1, 2}` and not at `3`. -/
def P_bad (x : ℤ) : ℤ :=
  x * (x - 1) * (x - 2)

/-- A degree-3 copy polynomial is not fixed by the three evaluations `{0, 1, 2}`. -/
theorem three_point_cubic_forgery_counterexample :
    P_bad 0 = 0 ∧ P_bad 1 = 0 ∧ P_bad 2 = 0 ∧ P_bad 3 = 6 ∧ P_bad 3 ≠ 0 := by
  decide

variable {R : Type*} [CommRing R]

/-- Cubic in the Newton basis rooted at `r0`, `r1`, `r2`. -/
def newtonCubic (d0 d1 d2 d3 r0 r1 r2 x : R) : R :=
  d0 + d1 * (x - r0) + d2 * (x - r0) * (x - r1) +
    d3 * (x - r0) * (x - r1) * (x - r2)

/-- Four unit-spaced roots force every Newton coefficient of a cubic to vanish. -/
theorem four_point_newton_cubic_extractor
    (d0 d1 d2 d3 r0 r1 r2 r3 u10 u20 u21 u30 u31 u32 : R)
    (h0 : newtonCubic d0 d1 d2 d3 r0 r1 r2 r0 = 0)
    (h1 : newtonCubic d0 d1 d2 d3 r0 r1 r2 r1 = 0)
    (h2 : newtonCubic d0 d1 d2 d3 r0 r1 r2 r2 = 0)
    (h3 : newtonCubic d0 d1 d2 d3 r0 r1 r2 r3 = 0)
    (hu10 : (r1 - r0) * u10 = 1) (hu20 : (r2 - r0) * u20 = 1)
    (hu21 : (r2 - r1) * u21 = 1) (hu30 : (r3 - r0) * u30 = 1)
    (hu31 : (r3 - r1) * u31 = 1) (hu32 : (r3 - r2) * u32 = 1) :
    d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 := by
  have hd0 : d0 = 0 := by
    rw [← h0]
    simp only [newtonCubic]
    ring
  have hd1_mul : d1 * (r1 - r0) = 0 := by
    rw [← h1]
    simp only [newtonCubic, hd0]
    ring
  have hd1 : d1 = 0 := by
    calc
      d1 = d1 * ((r1 - r0) * u10) := by rw [hu10, mul_one]
      _ = d1 * (r1 - r0) * u10 := by rw [mul_assoc]
      _ = 0 := by rw [hd1_mul, zero_mul]
  have hd2_mul : d2 * (r2 - r0) * (r2 - r1) = 0 := by
    rw [← h2]
    simp only [newtonCubic, hd0, hd1]
    ring
  have hd2 : d2 = 0 := by
    calc
      d2 = d2 * ((r2 - r0) * u20) * ((r2 - r1) * u21) := by
        rw [hu20, hu21, mul_one, mul_one]
      _ = d2 * (r2 - r0) * (r2 - r1) * u20 * u21 := by ring
      _ = 0 := by rw [hd2_mul, zero_mul, zero_mul]
  have hd3_mul : d3 * (r3 - r0) * (r3 - r1) * (r3 - r2) = 0 := by
    rw [← h3]
    simp only [newtonCubic, hd0, hd1, hd2]
    ring
  have hd3 : d3 = 0 := by
    calc
      d3 = d3 * ((r3 - r0) * u30) * ((r3 - r1) * u31) * ((r3 - r2) * u32) := by
        rw [hu30, hu31, hu32, mul_one, mul_one, mul_one]
      _ = d3 * (r3 - r0) * (r3 - r1) * (r3 - r2) * u30 * u31 * u32 := by ring
      _ = 0 := by rw [hd3_mul, zero_mul, zero_mul, zero_mul]
  exact ⟨hd0, hd1, hd2, hd3⟩

/-- A zero Newton cubic is the zero function. -/
theorem newton_zero_implies_vanish_everywhere
    (r0 r1 r2 : R) {d0 d1 d2 d3 : R}
    (h : d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0) :
    ∀ x : R, newtonCubic d0 d1 d2 d3 r0 r1 r2 x = 0 := by
  rcases h with ⟨hd0, hd1, hd2, hd3⟩
  intro x
  simp only [newtonCubic, hd0, hd1, hd2, hd3]
  ring

/-- On `ℤ × ℤ` the gaps `(1,0)`, `(2,0)`, `(3,0)` are zero-divisors, so four
roots need not kill the leading Newton coefficient. -/
theorem giraffe_nonunit_cubic_obstruction :
    let r0 : ℤ × ℤ := (0, 0)
    let r1 : ℤ × ℤ := (1, 0)
    let r2 : ℤ × ℤ := (2, 0)
    let r3 : ℤ × ℤ := (3, 0)
    let d0 : ℤ × ℤ := (0, 0)
    let d1 : ℤ × ℤ := (0, 0)
    let d2 : ℤ × ℤ := (0, 0)
    let d3 : ℤ × ℤ := (0, 1)
    newtonCubic d0 d1 d2 d3 r0 r1 r2 r0 = 0 ∧
      newtonCubic d0 d1 d2 d3 r0 r1 r2 r1 = 0 ∧
      newtonCubic d0 d1 d2 d3 r0 r1 r2 r2 = 0 ∧
      newtonCubic d0 d1 d2 d3 r0 r1 r2 r3 = 0 ∧
      d3 ≠ 0 ∧
      newtonCubic d0 d1 d2 d3 r0 r1 r2 (0, 1) ≠ 0 ∧
      (r1 - r0) * (0, 1) = (0, 0) := by
  decide

end VerifiedGiraffe.GiraffeSoundnessExtractor

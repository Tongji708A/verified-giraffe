import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
Giraffe (Wahby et al., ACM CCS 2017) builds the multilinear equality table bottom-up.
Layer `k + 1` reuses every entry of layer `k`, so the multiplication count is
`∑_{k < s} 2^{k + 1} = 2^{s + 1} - 2`, linear in the table size `2^s`.
-/

namespace VerifiedGiraffe.MemoizedEqTable

variable {R : Type*} [CommRing R]

/-- One subtraction produces the length-1 table `(1 - τ0, τ0)`. -/
def layer0 (τ0 : R) : R × R :=
  (1 - τ0, τ0)

def step1SubCount : ℕ := 1

def e00 (τ0 τ1 : R) : R := (1 - τ0) * (1 - τ1)
def e01 (τ0 τ1 : R) : R := (1 - τ0) * τ1
def e10 (τ0 τ1 : R) : R := τ0 * (1 - τ1)
def e11 (τ0 τ1 : R) : R := τ0 * τ1

/-- Four multiplications produce the length-2 table from `layer0`. -/
def eqTable2 (τ0 τ1 : R) : R × R × R × R :=
  let t0_0 := (layer0 τ0).1
  let t0_1 := (layer0 τ0).2
  (t0_0 * (1 - τ1), t0_0 * τ1, t0_1 * (1 - τ1), t0_1 * τ1)

def step2MulCount : ℕ := 4

theorem eqTable2_eq_entries (τ0 τ1 : R) :
    eqTable2 τ0 τ1 = (e00 τ0 τ1, e01 τ0 τ1, e10 τ0 τ1, e11 τ0 τ1) := by
  simp [eqTable2, layer0, e00, e01, e10, e11]

/-- The four memoized entries of `eq` on two bits sum to `1`. -/
theorem memoized_eq2_sum_one (τ0 τ1 : R) :
    e00 τ0 τ1 + e01 τ0 τ1 + e10 τ0 τ1 + e11 τ0 τ1 = 1 := by
  simp only [e00, e01, e10, e11]
  ring

/-- One extension step: each `eq2` entry splits by `(1 - τ2)` and `τ2`. -/
def extendEntry (e τ : R) : R × R :=
  (e * (1 - τ), e * τ)

def eq3FromEq2 (τ0 τ1 τ2 : R) : (R × R) × (R × R) × (R × R) × (R × R) :=
  (extendEntry (e00 τ0 τ1) τ2, extendEntry (e01 τ0 τ1) τ2,
    extendEntry (e10 τ0 τ1) τ2, extendEntry (e11 τ0 τ1) τ2)

theorem extendEntry_sum (e τ : R) : (extendEntry e τ).1 + (extendEntry e τ).2 = e := by
  simp only [extendEntry]
  ring

/-- Splitting each of the four `eq2` entries by `(1 - τ2)` and `τ2` yields `eq3`, summing to `1`. -/
theorem memoized_eq3_step_from_eq2 (τ0 τ1 τ2 : R) :
    e00 τ0 τ1 * (1 - τ2) + e00 τ0 τ1 * τ2
      + e01 τ0 τ1 * (1 - τ2) + e01 τ0 τ1 * τ2
      + e10 τ0 τ1 * (1 - τ2) + e10 τ0 τ1 * τ2
      + e11 τ0 τ1 * (1 - τ2) + e11 τ0 τ1 * τ2 = 1 := by
  have h2 := memoized_eq2_sum_one τ0 τ1
  calc
    e00 τ0 τ1 * (1 - τ2) + e00 τ0 τ1 * τ2
        + e01 τ0 τ1 * (1 - τ2) + e01 τ0 τ1 * τ2
        + e10 τ0 τ1 * (1 - τ2) + e10 τ0 τ1 * τ2
        + e11 τ0 τ1 * (1 - τ2) + e11 τ0 τ1 * τ2
      = (e00 τ0 τ1 + e01 τ0 τ1 + e10 τ0 τ1 + e11 τ0 τ1) * ((1 - τ2) + τ2) := by ring
    _ = 1 * ((1 - τ2) + τ2) := by rw [h2]
    _ = 1 := by ring

/-- Memoized multiplications through `s` layers: `2 + 4 + … + 2^s`. -/
def memoizedMulWork (s : ℕ) : ℕ :=
  ∑ k ∈ Finset.range s, 2 ^ (k + 1)

/-- Naive per-row work is `s` multiplications on each of the `2^s` rows. -/
def naiveMulWork (s : ℕ) : ℕ :=
  s * 2 ^ s

theorem geometric_halving_closed_form (s : ℕ) :
    (∑ k ∈ Finset.range s, 2 ^ (k + 1)) = 2 ^ (s + 1) - 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self, ih]
    have hle : 2 ≤ 2 ^ (s + 1) := by
      have hpow : 2 ^ 1 ≤ 2 ^ (s + 1) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left 1 s)
      simpa using hpow
    have hjoin : 2 ^ (s + 1) + (2 ^ (s + 1) - 2) = 2 ^ (s + 1) + 2 ^ (s + 1) - 2 := by
      simpa [Nat.add_comm] using (Nat.add_sub_assoc hle (2 ^ (s + 1))).symm
    calc
      2 ^ (s + 1) + (2 ^ (s + 1) - 2) = 2 ^ (s + 1) + 2 ^ (s + 1) - 2 := hjoin
      _ = 2 * 2 ^ (s + 1) - 2 := by rw [Nat.two_mul]
      _ = 2 ^ (s + 1) * 2 - 2 := by rw [Nat.mul_comm]
      _ = 2 ^ (s + 2) - 2 := by rw [← Nat.pow_succ]
      _ = 2 ^ (s + 1 + 1) - 2 := by rfl

theorem memoizedMulWork_closed (s : ℕ) :
    memoizedMulWork s = 2 ^ (s + 1) - 2 :=
  geometric_halving_closed_form s

/-- For `s ≥ 3` the closed memoized cost is strictly below the naive cost. -/
theorem memoized_beats_naive_muls (s : ℕ) (hs : 3 ≤ s) :
    2 ^ (s + 1) - 2 < s * 2 ^ s := by
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  have h2s : 2 < s := by omega
  have hmul : 2 * 2 ^ s < s * 2 ^ s := Nat.mul_lt_mul_of_pos_right h2s hp
  have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
  have hsub : 2 * 2 ^ s - 2 < 2 * 2 ^ s :=
    Nat.sub_lt (Nat.mul_pos (by decide) hp) (by decide)
  rw [hpow]
  exact Nat.lt_trans hsub hmul

theorem memoizedWork_lt_naive (s : ℕ) (hs : 3 ≤ s) :
    memoizedMulWork s < naiveMulWork s := by
  rw [memoizedMulWork_closed, naiveMulWork]
  exact memoized_beats_naive_muls s hs

end VerifiedGiraffe.MemoizedEqTable

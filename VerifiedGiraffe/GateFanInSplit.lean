import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
Giraffe (Wahby et al., ACM CCS 2017) ends the copy-sumcheck at a random `r_copy`.
The equality polynomial collapses to the scalar `copyEq τ_copy r_copy`. What remains
is one circuit: a sum over gates, each with two input wires. The verifier then runs
a two-phase sumcheck, first in the right wire and then in the left wire. Between
those phases the two claimed wire books are joined by the affine line `f_line`.
-/

namespace VerifiedGiraffe.GateFanInSplit

open Finset BigOperators

variable {R : Type*} [CommRing R]

/-- Equality weight of one collapsed copy coordinate. -/
def copyEq (τ r : R) : R :=
  (1 - τ) * (1 - r) + τ * r

/-- Affine path through two multilinear books on the wire index. -/
def f_line {G : ℕ} (V_u V_v : Fin G → R) (t : R) (w : Fin G) : R :=
  (1 - t) * V_u w + t * V_v w

/-- Add-gate plus mul-gate contribution of one ordered wire pair. -/
def gatePair {G : ℕ} (addPred mulPred : Fin G → Fin G → R) (V : Fin G → R)
    (u v : Fin G) : R :=
  addPred u v * (V u + V v) + mulPred u v * (V u * V v)

/-- A constant left factor slides out of a finset sum. -/
theorem left_mul_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : R) (f : ι → R) :
    ∑ i ∈ s, a * f i = a * ∑ i ∈ s, f i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, ih, mul_add]

/-- Phase 1 pulls the left-wire value out of the sum over the right wire. -/
theorem phase1_collapse_right_wire {G : ℕ}
    (mulPred : Fin G → Fin G → R) (V_collapsed : Fin G → R) :
    ∑ u : Fin G, ∑ v : Fin G, mulPred u v * V_collapsed u * V_collapsed v
      = ∑ u : Fin G,
          V_collapsed u * (∑ v : Fin G, mulPred u v * V_collapsed v) := by
  have hcomm : ∀ u v : Fin G,
      mulPred u v * V_collapsed u * V_collapsed v
        = V_collapsed u * (mulPred u v * V_collapsed v) := by
    intro u v
    ring
  simp_rw [hcomm]
  refine sum_congr rfl fun u _ => ?_
  exact left_mul_sum univ (V_collapsed u) fun v => mulPred u v * V_collapsed v

/-- The summed gate polynomial is the sum of the add claim and the mul claim. -/
theorem add_and_mul_pred_combine {G : ℕ}
    (addPred mulPred : Fin G → Fin G → R) (V : Fin G → R) :
    ∑ u : Fin G, ∑ v : Fin G,
        (addPred u v * (V u + V v) + mulPred u v * (V u * V v))
      = (∑ u : Fin G, ∑ v : Fin G, addPred u v * (V u + V v))
        + (∑ u : Fin G, ∑ v : Fin G, mulPred u v * (V u * V v)) := by
  simp only [sum_add_distrib]

/-- Once `E` is the scalar `e_val = copyEq τ_copy r_copy`, it factors out of the gate sum. -/
theorem copy_bound_reduces_to_single_circuit {G : ℕ}
    (τ_copy r_copy : R) (gateTerm : Fin G → R)
    (e_val : R) (h_eval : e_val = copyEq τ_copy r_copy) :
    ∑ u : Fin G, e_val * gateTerm u = e_val * ∑ u : Fin G, gateTerm u := by
  subst h_eval
  exact left_mul_sum univ (copyEq τ_copy r_copy) gateTerm

/-- The line through the two wire books hits `V_u` at `0` and `V_v` at `1`. -/
theorem line_restriction_recombines_two_claims {G : ℕ} (V_u V_v : Fin G → R) :
    f_line V_u V_v 0 = V_u ∧ f_line V_u V_v 1 = V_v := by
  constructor <;> funext w <;> simp [f_line]

/-- An add-gate distributes across its two input wires before either phase. -/
theorem add_pred_splits_wires {G : ℕ}
    (addPred : Fin G → Fin G → R) (V : Fin G → R) :
    ∑ u : Fin G, ∑ v : Fin G, addPred u v * (V u + V v)
      = (∑ u : Fin G, ∑ v : Fin G, addPred u v * V u)
        + ∑ u : Fin G, ∑ v : Fin G, addPred u v * V v := by
  have hsplit : ∀ u v : Fin G,
      addPred u v * (V u + V v) = addPred u v * V u + addPred u v * V v := by
    intro u v
    ring
  simp_rw [hsplit]
  simp only [sum_add_distrib]

/-- The full gate sum is `copyEq` times one circuit, then splits into add and mul. -/
theorem two_phase_claim_after_copy {G : ℕ}
    (τ_copy r_copy : R) (addPred mulPred : Fin G → Fin G → R) (V : Fin G → R) :
    ∑ u : Fin G, copyEq τ_copy r_copy * ∑ v : Fin G, gatePair addPred mulPred V u v
      = copyEq τ_copy r_copy
        * ((∑ u : Fin G, ∑ v : Fin G, addPred u v * (V u + V v))
          + ∑ u : Fin G, ∑ v : Fin G, mulPred u v * (V u * V v)) := by
  have hfactor :=
    copy_bound_reduces_to_single_circuit τ_copy r_copy
      (fun u => ∑ v : Fin G, gatePair addPred mulPred V u v)
      (copyEq τ_copy r_copy) rfl
  have hsplit := add_and_mul_pred_combine addPred mulPred V
  simp only [gatePair] at hfactor ⊢
  rw [hfactor, hsplit]

/-- Summing the restricted books at the endpoints recovers the two separate claims. -/
theorem line_sum_hits_both_books {G : ℕ} (V_u V_v : Fin G → R) :
    (∑ w : Fin G, f_line V_u V_v 0 w) + ∑ w : Fin G, f_line V_u V_v 1 w
      = (∑ w : Fin G, V_u w) + ∑ w : Fin G, V_v w := by
  rcases line_restriction_recombines_two_claims V_u V_v with ⟨h0, h1⟩
  rw [h0, h1]

end VerifiedGiraffe.GateFanInSplit

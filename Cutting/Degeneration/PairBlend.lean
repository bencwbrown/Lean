module

public import Cutting.Degeneration.RegularCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing a pair while contracting its product

Prescribe the difference and product of its two nonnegative moments.
The positive quadratic root gives the new moments continuously. Their
cost is bounded by the linear interpolation of the original cost and
the cost of a zero-product pair.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

theorem pair_blend (z w : ℂ) (r : ℝ) :
    ∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧
      a 0 = coordMoment z ∧ b 0 = coordMoment w ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a s ∧ 0 ≤ b s ∧
        a s - b s = (1-s)*(coordMoment z - coordMoment w) + s*r ∧
        a s*b s = (1-s)^2*coordMoment z*coordMoment w ∧
        b s ≤ (1-s)*coordMoment w + s*max 0 (-r) := by
  let Z := coordMoment z
  let W := coordMoment w
  have hz : 0 ≤ Z := coordMoment_nonneg z
  have hw : 0 ≤ W := coordMoment_nonneg w
  let l := fun s : ℝ => (1-s)*(Z-W) + s*r
  let p := fun s : ℝ => (1-s)^2*Z*W
  let u := fun s : ℝ => Real.sqrt ((l s)^2 + 4*p s)
  have h₀ : u 0 = Z+W := by
    unfold u l p
    rw [show ((1-0)*(Z-W)+0*r)^2 + 4*((1-0)^2*Z*W) = (Z+W)^2 by ring,
      Real.sqrt_sq (add_nonneg hz hw)]
  let a := fun s => (u s + l s)/2
  let b := fun s => (u s - l s)/2
  refine ⟨a, b, by unfold a u l p; fun_prop, by unfold b u l p; fun_prop, ?_, ?_, ?_⟩
  · change (u 0 + l 0)/2 = Z
    rw [h₀]
    unfold l
    ring
  · change (u 0 - l 0)/2 = W
    rw [h₀]
    unfold l
    ring
  intro s hs
  have hp : 0 ≤ p s := mul_nonneg (mul_nonneg (sq_nonneg _) hz) hw
  have hu : (u s)^2 = (l s)^2 + 4*p s :=
    Real.sq_sqrt (by linarith [sq_nonneg (l s)])
  have hle : |l s| ≤ u s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have ha : 0 ≤ a s := div_nonneg (by linarith [(abs_le.mp hle).1]) zero_le_two
  have hb : 0 ≤ b s := div_nonneg (sub_nonneg.mpr (abs_le.mp hle).2) zero_le_two
  have hdiff : a s - b s = l s := by unfold a b; ring
  have hprod : a s * b s = p s := by unfold a b; nlinarith
  refine ⟨ha, hb, hdiff, hprod, ?_⟩
  let A := (1-s)*Z + s*max 0 r
  let B := (1-s)*W + s*max 0 (-r)
  have hd : A - B = l s := by
    unfold A B l
    rcases le_total r 0 with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
      ring
  have hz' := mul_nonneg (sub_nonneg.mpr hs.2) hz
  have hw' := mul_nonneg (sub_nonneg.mpr hs.2) hw
  have hA : (1-s)*Z ≤ A := le_add_of_nonneg_right (mul_nonneg hs.1 (le_max_left _ _))
  have hB : (1-s)*W ≤ B := le_add_of_nonneg_right (mul_nonneg hs.1 (le_max_left _ _))
  have hAB : p s ≤ A*B := by
    rw [show p s = ((1-s)*Z)*((1-s)*W) by unfold p; ring]
    exact mul_le_mul hA hB hw' (hz'.trans hA)
  change b s ≤ B
  by_contra! h
  have ha' : A < a s := by linarith
  have hlt : A*B < a s*b s :=
    (mul_le_mul_of_nonneg_left h.le (hz'.trans hA)).trans_lt
      (mul_lt_mul_of_pos_right ha' ((hw'.trans hB).trans_lt h))
  exact hlt.not_ge (hprod.le.trans hAB)

end Cutting.Degeneration.Transport

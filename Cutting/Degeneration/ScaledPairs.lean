module

public import Cutting.Degeneration.TransportFamily
import Mathlib.Analysis.Real.Sqrt

/-!
# Bounded pair velocities at the square-root scale

In the equations zᵢ wᵢ = cᵢ q + t bᵢ we allow both entries of a pair
to vanish. When every pair has an entry of size at least √t we hold q
fixed. Otherwise one small pair bounds q in terms of t, so every product
has size at most a constant times t. In this case we vary q too.
The resulting pair velocities vary at most one entry of each pair.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

/-- Solve one multiplication equation, including a zero denominator. -/
private theorem boundedFactor {C : ℝ} (hC : 0 ≤ C) {w D : ℂ}
    (h : ‖D‖ ≤ C * ‖w‖) : ∃ Z : ℂ, Z * w = D ∧ ‖Z‖ ≤ C := by
  by_cases hw : w = 0
  · rw [hw, norm_zero, mul_zero] at h
    have hd : D = 0 := norm_le_zero_iff.mp h
    exact ⟨0, (zero_mul _).trans hd.symm, (norm_zero).trans_le hC⟩
  · refine ⟨D / w, div_mul_cancel₀ D hw, ?_⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hw)]
    exact h

private theorem boundedPair {C : ℝ} (hC : 0 ≤ C) {z w D : ℂ}
    (h : ‖D‖ ≤ C * max ‖z‖ ‖w‖) :
    ∃ Z W : ℂ, Z * W = 0 ∧ Z * w + z * W = D ∧ ‖Z‖ ≤ C ∧ ‖W‖ ≤ C := by
  rcases le_total ‖z‖ ‖w‖ with hz | hw
  · rw [max_eq_right hz] at h
    obtain ⟨Z,hZ,hZ'⟩ := boundedFactor hC h
    exact ⟨Z, 0, mul_zero _, by rw [mul_zero, add_zero, hZ], hZ', norm_zero.trans_le hC⟩
  · rw [max_eq_left hw] at h
    obtain ⟨W,hW,hW'⟩ := boundedFactor hC h
    exact ⟨0, W, zero_mul _, by rw [zero_mul, zero_add, mul_comm, hW], norm_zero.trans_le hC, hW'⟩

private theorem scaledProduct {t C : ℝ} (ht : 0 < t) (hC : 1 ≤ C)
    {z w : ℂ} (h : ‖z * w‖ ≤ C * t) :
    ‖z * w / (Real.sqrt t : ℂ)‖ ≤ C * max ‖z‖ ‖w‖ := by
  have hs := Real.sqrt_pos.mpr ht
  rw [norm_div, Complex.norm_of_nonneg hs.le, div_le_iff₀ hs]
  rcases le_total (Real.sqrt t) (max ‖z‖ ‖w‖) with hl | hsml
  · apply h.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Real.mul_self_sqrt ht.le).symm.trans_le
      (mul_le_mul_of_nonneg_right hl hs.le)) (zero_le_one.trans hC)
  · rw [norm_mul]
    exact mul_le_mul ((le_max_left _ _).trans
      (le_mul_of_one_le_left ((norm_nonneg z).trans (le_max_left _ _)) hC))
      ((le_max_right _ _).trans hsml) (norm_nonneg _)
      (mul_nonneg (zero_le_one.trans hC) ((norm_nonneg z).trans (le_max_left _ _)))

/-- For bounded b we may choose one axis velocity u and bounded velocities
in every pair, with a constant independent of t and of the point. -/
theorem scaled_pairs {ι : Type*} [Fintype ι] (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ (q : ℂ) (b z w : ι → ℂ),
      (∀ i, ‖b i‖ ≤ B) → (∀ i, z i * w i = c i * q + (t : ℂ) * b i) →
      ∃ (u : ℂ) (Z W : ι → ℂ), ∀ i, Z i * W i = 0 ∧
        Z i * w i + z i * W i = c i * u + (Real.sqrt t : ℂ) * b i ∧
        ‖Z i‖ ≤ C ∧ ‖W i‖ ≤ C := by
  let A := ‖fun i => (c i)⁻¹‖ * (1 + B)
  let C := max 1 (‖c‖ * A + B)
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) (add_nonneg zero_le_one hB)
  have hC : 1 ≤ C := le_max_left _ _
  have hC' := zero_lt_one.trans_le hC
  have hB' : B ≤ C := (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) hA)).trans
    (le_max_right _ _)
  refine ⟨C,hC',?_⟩
  intro t ht q b z w hb hp
  have hs := Real.sqrt_pos.mpr ht
  suffices ∃ u : ℂ, ∀ i,
      ‖c i * u + (Real.sqrt t : ℂ) * b i‖ ≤ C * max ‖z i‖ ‖w i‖ by
    obtain ⟨u,hu⟩ := this
    choose Z W hZW using fun i => boundedPair hC'.le (hu i)
    exact ⟨u,Z,W,hZW⟩
  by_cases hlarge : ∀ i, Real.sqrt t ≤ max ‖z i‖ ‖w i‖
  · refine ⟨0, fun i => ?_⟩
    rw [mul_zero, zero_add, norm_mul, Complex.norm_of_nonneg hs.le, mul_comm]
    exact mul_le_mul ((hb i).trans hB') (hlarge i) hs.le hC'.le
  obtain ⟨k,hk⟩ := not_forall.mp hlarge
  have hsmall := (not_le.mp hk).le
  have hprod : ‖z k * w k‖ ≤ t := by
    rw [norm_mul]
    exact (mul_le_mul ((le_max_left _ _).trans hsmall) ((le_max_right _ _).trans hsmall)
      (norm_nonneg _) hs.le).trans_eq (Real.mul_self_sqrt ht.le)
  have htb (i) : ‖(t : ℂ) * b i‖ ≤ B * t := by
    rw [norm_mul, Complex.norm_of_nonneg ht.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb i) ht.le
  have hq : ‖q‖ ≤ A * t := by
    have he : q = (c k)⁻¹ * (z k * w k - (t : ℂ) * b k) := by
      rw [hp, add_sub_cancel_right, inv_mul_cancel_left₀ (hc k)]
    rw [he, norm_mul]
    unfold A
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul (norm_le_pi_norm (fun i => (c i)⁻¹) k)
      ((norm_sub_le _ _).trans (add_le_add hprod (htb k))) (norm_nonneg _) (norm_nonneg _)
  refine ⟨q / (Real.sqrt t : ℂ), fun i => ?_⟩
  have hprod' : ‖z i * w i‖ ≤ C * t := by
    rw [hp]
    apply (norm_add_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 (‖c‖ * A + B)) ht.le)
    rw [add_mul, mul_assoc, norm_mul]
    exact add_le_add (mul_le_mul (norm_le_pi_norm c i) hq (norm_nonneg _) (norm_nonneg _)) (htb i)
  have he : c i * (q / (Real.sqrt t : ℂ)) + (Real.sqrt t : ℂ) * b i =
      z i * w i / (Real.sqrt t : ℂ) := by
    rw [hp, ← mul_div_assoc, add_div]
    congr 1
    have hn : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    rw [eq_div_iff hn, mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
  rw [he]
  exact scaledProduct ht hC hprod'

end Cutting.Degeneration.Transport

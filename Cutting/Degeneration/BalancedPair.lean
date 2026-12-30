module

public import Cutting.Degeneration.PairSection
import Mathlib.Tactic.Linarith

/-!
# Varying one product at fixed balance

To approximate a particular central point we need a section through
its given pair. On a wall both moduli equal the square root of the
modulus of the product. This gives continuity even at the zero pair,
where the phase of the product need not converge.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

private def zeroRadius (q : ℂ) : ℂ := (Real.sqrt ‖q‖ : ℂ)

private theorem zeroRadius_ne {q : ℂ} (h : q ≠ 0) : zeroRadius q ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr h)).ne'

private theorem zeroRadius_norm (q : ℂ) : ‖zeroRadius q‖ = Real.sqrt ‖q‖ :=
  Complex.norm_of_nonneg (Real.sqrt_nonneg _)

private theorem partner_norm (q : ℂ) : ‖q / zeroRadius q‖ = Real.sqrt ‖q‖ := by
  by_cases h : q = 0
  · simp [h]
  rw [norm_div, zeroRadius_norm, div_eq_iff (Real.sqrt_pos.mpr (norm_pos_iff.mpr h)).ne',
    Real.mul_self_sqrt (norm_nonneg _)]

private theorem zeroRadius_continuous : Continuous zeroRadius :=
  Complex.continuous_ofReal.comp continuous_id.norm.sqrt

private theorem partner_continuous : Continuous (fun q => q / zeroRadius q) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases h : q = 0
  · subst q
    unfold ContinuousAt
    simp only [zero_div]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [partner_norm]
    have hc : Continuous (fun q : ℂ => Real.sqrt ‖q‖) := continuous_id.norm.sqrt
    simpa only [norm_zero, Real.sqrt_zero] using hc.tendsto 0
  · exact continuousAt_id.div zeroRadius_continuous.continuousAt (zeroRadius_ne h)

private theorem zero_phase {z w : ℂ} (h : coordMoment z - coordMoment w = 0) :
    ∃ γ : ℂ, Complex.normSq γ = 1 ∧ z = γ * zeroRadius (z * w) ∧
      w = γ⁻¹ * ((z * w) / zeroRadius (z * w)) := by
  have he : Complex.normSq z = Complex.normSq w := by unfold coordMoment at h; linarith
  by_cases hz : z = 0
  · have hw : w = 0 := Complex.normSq_eq_zero.mp (by rw [← he, hz, map_zero])
    exact ⟨1, by simp [hz, hw, zeroRadius]⟩
  have hn : ‖z‖ = ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_sq (norm_nonneg w),
      Complex.sq_norm, Complex.sq_norm, he]
  have hr : zeroRadius (z * w) = (‖z‖ : ℂ) := by
    rw [zeroRadius, norm_mul, ← hn, Real.sqrt_mul_self (norm_nonneg _)]
  have hne : zeroRadius (z * w) ≠ 0 := by
    rw [hr]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  let γ := z / zeroRadius (z * w)
  have hu : Complex.normSq γ = 1 := by
    unfold γ
    rw [Complex.normSq_div, hr, Complex.normSq_ofReal,
      ← sq, Complex.sq_norm, div_self (Complex.normSq_pos.mpr hz).ne']
  refine ⟨γ, hu, (div_mul_cancel₀ _ hne).symm, ?_⟩
  rw [mul_div_right_comm, show z / zeroRadius (z * w) = γ from rfl,
    inv_mul_cancel_left₀ (div_ne_zero hz hne)]

private theorem phase_section {z w γ : ℂ} {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hp : ∀ q, a q * b q = q)
    (hm : ∀ q, coordMoment (a q) - coordMoment (b q) = coordMoment z - coordMoment w)
    (hγ : Complex.normSq γ = 1) (hz : z = γ * a (z * w)) (hw : w = γ⁻¹ * b (z * w)) :
    ∃ f : ℂ → ℂ × ℂ, f (z * w) = (z,w) ∧ Continuous f ∧
      ∀ q, (f q).1 * (f q).2 = q ∧
        coordMoment (f q).1 - coordMoment (f q).2 = coordMoment z - coordMoment w := by
  have hn : γ ≠ 0 := Complex.normSq_pos.mp (by rw [hγ]; exact zero_lt_one)
  refine ⟨fun q => (γ * a q, γ⁻¹ * b q), Prod.ext hz.symm hw.symm,
    (continuous_const.mul ha).prodMk (continuous_const.mul hb), fun q => ⟨?_, ?_⟩⟩
  · change γ * a q * (γ⁻¹ * b q) = q
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hn, one_mul, hp]
  · change coordMoment (γ * a q) - coordMoment (γ⁻¹ * b q) = _
    rw [← hm q, coordMoment, coordMoment, map_mul, map_mul, map_inv₀, hγ, inv_one,
      one_mul, one_mul]
    rfl

/-- Every balanced pair lies on a continuous section of multiplication,
including a pair with both entries zero. -/
theorem perturb_pair_continuous (z w : ℂ) :
    ∃ f : ℂ → ℂ × ℂ, f (z * w) = (z,w) ∧ Continuous f ∧
      ∀ q, (f q).1 * (f q).2 = q ∧
        coordMoment (f q).1 - coordMoment (f q).2 = coordMoment z - coordMoment w := by
  by_cases h : coordMoment z - coordMoment w = 0
  · obtain ⟨γ,hγ,hz,hw⟩ := zero_phase h
    refine phase_section zeroRadius_continuous partner_continuous ?_ ?_ hγ hz hw
    · intro q
      by_cases hq : q = 0
      · simp [hq]
      exact mul_div_cancel₀ _ (zeroRadius_ne hq)
    · intro q
      rw [h, coordMoment, coordMoment, ← Complex.sq_norm, ← Complex.sq_norm,
        zeroRadius_norm, partner_norm, sub_self]
  · obtain ⟨γ,⟨hγ,hz,hw⟩,_⟩ := section_orbit h rfl (one_mul (z * w)).symm
    exact phase_section (sectionZ_contDiff h 1).continuous (sectionW_contDiff h 1).continuous
      (fun q => (section_product h 1 q).trans (one_mul q)) (section_moment h 1) hγ hz hw

theorem perturb_pair (z w : ℂ) :
    ∃ f : ℂ → ℂ × ℂ, f (z * w) = (z,w) ∧ ContinuousAt f (z * w) ∧
      ∀ q, (f q).1 * (f q).2 = q ∧
        coordMoment (f q).1 - coordMoment (f q).2 = coordMoment z - coordMoment w := by
  obtain ⟨f, hf, hc, hm⟩ := perturb_pair_continuous z w
  exact ⟨f, hf, hc.continuousAt, hm⟩

end Cutting.Degeneration.Transport

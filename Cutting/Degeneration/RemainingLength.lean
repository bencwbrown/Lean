module

public import Cutting.Degeneration.GradientRate
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Integrable speed and the length remaining before the central fibre

We compute the improper integral and prove the distance estimate
directly by comparison with its primitive. The latter proof needs no
continuity of the derivative near the singular fibre.
-/

@[expose] public noncomputable section

open MeasureTheory Set
namespace Cutting.Degeneration.Transport.GradientRate

variable (R : GradientRate) {s t : ℝ}

private theorem speed_eq {u : ℝ} (hu : 0 ≤ u) :
    R.speed u = u ^ (-R.γ) / R.a := by
  rw [speed, Real.rpow_neg hu, one_div, mul_inv_rev, div_eq_mul_inv]

theorem intervalIntegrable_speed (ht : 0 ≤ t) :
    IntervalIntegrable R.speed volume 0 t := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (neg_lt_neg R.hγ1)
  refine (h.div_const R.a).congr_uIoo ?_
  rw [uIoo_of_le ht]
  exact fun _ hu => (R.speed_eq hu.1.le).symm

/-- The exponent is strictly below one, so there is no divergent term at zero. -/
theorem integral_speed (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, R.speed u) = R.radius t := by
  have he : EqOn R.speed (fun u => u ^ (-R.γ) / R.a) (Ioo 0 t) :=
    fun _ hu => R.speed_eq hu.1.le
  rw [intervalIntegral.integral_congr_Ioo_of_le ht he, intervalIntegral.integral_div,
    integral_rpow (Or.inl (neg_lt_neg R.hγ1)), neg_add_eq_sub,
    Real.zero_rpow R.exponent_pos.ne', sub_zero, div_div, mul_comm, radius]

/-- A measurable speed dominated on the positive interval has finite
total length bounded by the radius. No value is prescribed at zero. -/
theorem integral_le {v : ℝ → ℝ} (ht : 0 ≤ t)
    (hm : AEStronglyMeasurable v (volume.restrict (Ioc 0 t)))
    (hv : ∀ u ∈ Ioc 0 t, 0 ≤ v u ∧ v u ≤ R.speed u) :
    IntervalIntegrable v volume 0 t ∧ (∫ u in (0 : ℝ)..t, v u) ≤ R.radius t := by
  have hs := R.intervalIntegrable_speed ht
  have hi : IntervalIntegrable v volume 0 t := by
    refine hs.mono_fun' ?_ ?_
    · rwa [uIoc_of_le ht]
    · rw [uIoc_of_le ht]
      refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
      intro u hu
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hv u hu).1] using (hv u hu).2
  refine ⟨hi, ?_⟩
  rw [← R.integral_speed ht]
  exact intervalIntegral.integral_mono_on_of_le_Ioo ht hi hs fun u hu =>
    (hv u ⟨hu.1,hu.2.le⟩).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

/-- Compare the distance travelled with the increment of the power
primitive on any compact subinterval away from zero. -/
theorem dist_le (hs : 0 < s) (hst : s ≤ t)
    (hf : ∀ u ∈ Icc s t, ∃ v, HasDerivAt f v u ∧ ‖v‖ ≤ R.speed u) :
    dist (f s) (f t) ≤ R.radius t - R.radius s := by
  have hd (u) (hu : u ∈ Icc s t) : HasDerivAt f (deriv f u) u ∧
      ‖deriv f u‖ ≤ R.speed u := by
    obtain ⟨v,hv,hb⟩ := hf u hu
    rw [hv.deriv]
    exact ⟨hv,hb⟩
  have hc : ContinuousOn f (Icc s t) := fun u hu =>
    (hd u hu).1.continuousAt.continuousWithinAt
  rw [dist_comm, dist_eq_norm]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f' := deriv f) (B := fun u => R.radius u - R.radius s) (B' := R.speed)
    (hc.sub continuousOn_const) ?_ ?_ (R.continuous_radius.continuousOn.sub continuousOn_const)
    ?_ ?_ (right_mem_Icc.mpr hst)
  · exact fun u hu => ((hd u (Ico_subset_Icc_self hu)).1.sub_const _).hasDerivWithinAt
  · simp
  · exact fun _ hu => ((R.hasDerivAt (hs.trans_le hu.1)).sub_const _).hasDerivWithinAt
  · exact fun u hu => (hd u (Ico_subset_Icc_self hu)).2

end Cutting.Degeneration.Transport.GradientRate

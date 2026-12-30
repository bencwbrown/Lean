module

public import Cutting.Degeneration.FlatSpeed
public import Cutting.Degeneration.GradientRate
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A test velocity for the gradient bound

A lift of the base velocity √t of uniformly bounded ambient norm
gives the exponent 1/2. Cauchy–Schwarz uses the period-one metric,
which is also the one representing the differential of Re τ.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem flatMetric_nonneg (u : Ambient ι κ) : 0 ≤ flatMetric ι κ u u := by
  rw [flatMetric_self]
  exact div_nonneg (sq_nonneg _) (mul_pos zero_lt_two Real.pi_pos).le

theorem flatMetric_le_mul (u v : Ambient ι κ) :
    flatMetric ι κ u v ≤ flatSpeed u * flatSpeed v := by
  by_cases hu : u = 0
  · simp [hu, flatSpeed]
  have hn := flatMetric_nonneg ((flatMetric ι κ u u) • v - (flatMetric ι κ u v) • u)
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, flatMetric_symm v u] at hn
  have hsq : (flatMetric ι κ u v) ^ 2 ≤ flatMetric ι κ u u * flatMetric ι κ v v := by
    apply le_of_mul_le_mul_left _ (flatMetric_pos hu)
    nlinarith only [hn]
  rw [flatSpeed, flatSpeed, ← Real.sqrt_mul (flatMetric_nonneg u)]
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq))

/-- The constant is independent of the point, the residual value and
the parameter. Only a bound for the scaled lift is needed. -/
theorem gradientRate_of_tangent (ι κ : Type*) [Fintype ι] [Fintype κ]
    (C : ℝ) (hC : 0 < C) :
    ∃ R : GradientRate, R.γ = 1/2 ∧ ∀ {L : Axis κ →L[ℂ] (ι → ℂ)}
      {p g V : Ambient ι κ} {t : ℝ}, 0 < t → IsFamilyGradient L p g →
      FamilyVelocity L p V → V.1 = (Real.sqrt t : ℂ) → ‖V‖ ≤ C →
      R.lower t ≤ flatSpeed g := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Ambient ι κ) C).exists_bound_of_continuousOn
    flatSpeed_continuous.continuousOn
  have hb : 0 < max C B := hC.trans_le (le_max_left _ _)
  refine ⟨⟨(max C B)⁻¹, 1/2, inv_pos.mpr hb, by norm_num, by norm_num⟩, rfl, ?_⟩
  intro L p g V t _ hg hV hv hn
  have hs : flatSpeed V ≤ max C B := by
    have hle := hB _ (Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hn))
    exact (le_abs_self _).trans (hle.trans (le_max_right _ _))
  have h := flatMetric_le_mul g V
  rw [hg.2 V hV, hv, Complex.ofReal_re] at h
  change (max C B)⁻¹ * t ^ (1/2 : ℝ) ≤ flatSpeed g
  rw [← Real.sqrt_eq_rpow, inv_mul_eq_div, div_le_iff₀ hb]
  exact h.trans (mul_le_mul_of_nonneg_left hs (flatSpeed_nonneg g))

end Cutting.Degeneration.Transport

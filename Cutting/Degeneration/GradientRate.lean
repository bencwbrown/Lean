module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From a gradient inequality to a vanishing length bound

The parameter t is the remaining distance in the base. The speed
bound may be singular at zero. Its primitive is continuous there
precisely because we have chosen an exponent strictly below one.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

/-- Constants in the lower bound a t^γ for the gradient norm. -/
structure GradientRate where
  a : ℝ
  γ : ℝ
  ha : 0 < a
  hγ : 0 < γ
  hγ1 : γ < 1

namespace GradientRate

variable (R : GradientRate)

def lower (t : ℝ) : ℝ := R.a * t ^ R.γ

def speed (t : ℝ) : ℝ := 1 / (R.a * t ^ R.γ)

def radius (t : ℝ) : ℝ := t ^ (1 - R.γ) / (R.a * (1 - R.γ))

theorem exponent_pos : 0 < 1 - R.γ := sub_pos.mpr R.hγ1

theorem lower_pos {t : ℝ} (ht : 0 < t) : 0 < R.lower t :=
  mul_pos R.ha (Real.rpow_pos_of_pos ht _)

theorem speed_pos {t : ℝ} (ht : 0 < t) : 0 < R.speed t :=
  one_div_pos.mpr (R.lower_pos ht)

theorem radius_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ R.radius t :=
  div_nonneg (Real.rpow_nonneg ht _) (mul_pos R.ha R.exponent_pos).le

@[simp] theorem radius_zero : R.radius 0 = 0 := by
  rw [radius, Real.zero_rpow R.exponent_pos.ne', zero_div]

theorem continuous_radius : Continuous R.radius :=
  (Real.continuous_rpow_const R.exponent_pos.le).div_const _

theorem tendsto_zero : Tendsto R.radius (𝓝[>] 0) (𝓝 0) := by
  simpa only [R.radius_zero] using
    (R.continuous_radius.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

theorem hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt R.radius (R.speed t) t := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - R.γ) (Or.inl ht.ne')).div_const
    (R.a * (1 - R.γ))
  rw [show 1 - R.γ - 1 = -R.γ by ring, Real.rpow_neg ht.le] at h
  have he : (1 - R.γ) * (t ^ R.γ)⁻¹ / (R.a * (1 - R.γ)) = R.speed t := by
    have ha := R.ha
    have hg := R.exponent_pos
    have hp := Real.rpow_pos_of_pos ht R.γ
    unfold speed
    field_simp
  rw [he] at h
  exact h

end GradientRate

end Cutting.Degeneration.Transport

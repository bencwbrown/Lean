module

public import Cutting.Degeneration.RegularCriterion
import Mathlib.Tactic.Ring

/-!
# Rescaling a coordinate with its phase fixed

At a zero coordinate we choose phase one. The two new moments
determine the absolute value of the new product. Keeping the phases
fixed then scales the product by the prescribed nonnegative factor.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

def rayPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

private theorem rayPhase_unit (z : ℂ) : Complex.normSq (rayPhase z) = 1 := by
  by_cases h : z = 0
  · simp [h, rayPhase]
  rw [rayPhase, ite_eq_right h, Complex.normSq_div, Complex.normSq_ofReal, ← sq,
    Complex.sq_norm, div_self (Complex.normSq_pos.mpr h).ne']

def phaseRay (z : ℂ) (a : ℝ) : ℂ := rayPhase z * coreEntry a

theorem phaseRay_moment (z : ℂ) {a : ℝ} (ha : 0 ≤ a) : coordMoment (phaseRay z a) = a := by
  rw [phaseRay, coordMoment, map_mul, rayPhase_unit, one_mul]
  exact (coreEntry_moment a).trans (max_eq_right ha)

theorem phaseRay_initial (z : ℂ) : phaseRay z (coordMoment z) = z := by
  rw [phaseRay, coreEntry, max_eq_right (coordMoment_nonneg z), coordMoment,
    mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), ← Complex.sq_norm,
    Real.sqrt_sq (norm_nonneg _)]
  by_cases h : z = 0
  · simp [h]
  rw [rayPhase, ite_eq_right h, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr h))]

theorem phaseRay_continuous (z : ℂ) : Continuous (phaseRay z) := by
  unfold phaseRay coreEntry
  exact continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_const.max continuous_id)).sqrt)

theorem phaseRay_mul (z w : ℂ) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hm : a * b = t^2 * coordMoment z * coordMoment w) :
    phaseRay z a * phaseRay w b = (t : ℂ) * (z * w) := by
  have hcore : coreEntry a * coreEntry b = (t : ℂ) *
      (coreEntry (coordMoment z) * coreEntry (coordMoment w)) := by
    simp only [coreEntry, max_eq_right ha, max_eq_right hb,
      max_eq_right (coordMoment_nonneg _), ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [← Real.sqrt_mul (mul_nonneg zero_le_two ha),
      ← Real.sqrt_mul (mul_nonneg zero_le_two (coordMoment_nonneg z))]
    have he : 2 * a * (2 * b) = t^2 * (2 * coordMoment z * (2 * coordMoment w)) := by
      rw [mul_mul_mul_comm, hm]
      ring
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
  calc
    _ = (t : ℂ) * (phaseRay z (coordMoment z) * phaseRay w (coordMoment w)) := by
      unfold phaseRay
      rw [mul_mul_mul_comm, hcore]
      ring
    _ = _ := by rw [phaseRay_initial, phaseRay_initial]

end Cutting.Degeneration.Transport

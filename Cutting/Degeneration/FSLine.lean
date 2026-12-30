module

public import Cutting.Degeneration.DiscIntegral
public import Cutting.Degeneration.FubiniStudy
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The area of a projective line

Restrict the homogeneous formula to the section w ↦ (1,w) and
evaluate on the oriented real basis (1,I). Integrating this
density over the affine chart gives one for the period-one convention.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Filter Topology
namespace Cutting.Degeneration.Hopf

/-- Fubini–Study on the chart w ↦ [1:w], evaluated on (1,I). -/
def lineDensity (w : ℂ) : ℝ :=
  fs (1, fun _ : Unit => w) (0, fun _ => 1) (0, fun _ => Complex.I)

theorem lineDensity_eq (w : ℂ) :
    lineDensity w = 1 / (1 + Complex.normSq w) ^ 2 / Real.pi := by
  have hz : ((1, fun _ : Unit => w) : V Unit) ≠ 0 := by simp
  have h : star w * w = (Complex.normSq w : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  have hp : 0 < 1 + Complex.normSq w := add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg w)
  rw [lineDensity, fs_formula hz]
  simp only [herm, sq, Fintype.sum_unique, star_zero, star_one, one_mul, zero_mul, mul_zero,
    zero_add, map_one]
  rw [div_mul_eq_mul_div, mul_right_comm (star w) Complex.I, h, Complex.sub_im,
    Complex.div_ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
  field_simp [Real.pi_ne_zero]
  ring

/-- The area enclosed by the chart circle of radius R. -/
theorem lineArea_disc (R : ℝ) (hR : 0 ≤ R) :
    (∫ w in closedBall (0 : ℂ) R, lineDensity w) = R ^ 2 / (1 + R ^ 2) := by
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun x => x / (1 + x)) (1 / (1 + t) ^ 2) t := by
    have hn : 1 + t ≠ 0 := (add_pos_of_pos_of_nonneg one_pos ht).ne'
    simpa using (hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).const_add 1) hn
  have hc : ContinuousOn (fun t : ℝ => 1 / (1 + t) ^ 2) (Set.Ici 0) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun _ ht =>
      pow_ne_zero _ (add_pos_of_pos_of_nonneg one_pos ht).ne'
  simp_rw [lineDensity_eq]
  rw [integral_radial_derivative_disc (fun x => x / (1 + x))
    (fun t => 1 / (1 + t) ^ 2) hd hc R hR]
  simp

theorem lineArea_tendsto :
    Tendsto (fun R : ℝ => ∫ w in closedBall (0 : ℂ) R, lineDensity w) atTop (𝓝 1) := by
  have h : Tendsto (fun R : ℝ => 1 + R ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun R => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop two_ne_zero)
  have hl := (tendsto_inv_atTop_zero.comp h).const_sub 1
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [lineArea_disc R hR, Function.comp_apply]
  have hp : 0 < 1 + R ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg R)
  field_simp
  ring

/-- The integral over the entire affine chart, with Lebesgue measure. -/
theorem lineArea : (∫ w : ℂ, lineDensity w) = 1 := by
  have hc : Continuous lineDensity := by
    rw [show lineDensity = (fun w => 1 / (1 + Complex.normSq w) ^ 2 / Real.pi)
      from funext lineDensity_eq]
    exact (continuous_const.div ((continuous_const.add Complex.continuous_normSq).pow 2)
      (fun w => pow_ne_zero _ (add_pos_of_pos_of_nonneg one_pos
        (Complex.normSq_nonneg w)).ne')).div_const _
  have hn : 0 ≤ᵐ[volume] lineDensity := by
    filter_upwards with w
    change 0 ≤ lineDensity w
    rw [lineDensity_eq]
    exact div_nonneg (div_nonneg zero_le_one (sq_nonneg _)) Real.pi_pos.le
  have h := aecover_closedBall (μ := volume) (x := (0 : ℂ))
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  exact h.integral_eq_of_tendsto_of_nonneg_ae
    1 hn (fun R => hc.continuousOn.integrableOn_compact (isCompact_closedBall _ R)) lineArea_tendsto

/-- In the reduction at positive level r the chart has area r. -/
theorem lineArea_scaled (r : ℝ) : (∫ w : ℂ, r * lineDensity w) = r := by
  rw [integral_const_mul, lineArea, mul_one]

end Cutting.Degeneration.Hopf

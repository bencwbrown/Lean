module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Integrating a rotationally invariant two-form over a disc

A density g(|q|²)/π against the ordinary area measure gives the radial
integrand 2ρ g(ρ²). If g = F′ on the nonnegative half-line, the area
is F(r²) - F(0). We use the full closed disc, including the radius-zero case.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
namespace Cutting.Degeneration

/-- The angular integral cancels the factor of π in the area density. -/
theorem integral_radial_density_disc (g : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (∫ q : ℂ in closedBall 0 r, g (Complex.normSq q) / π) =
    ∫ ρ in (0 : ℝ)..r, g (ρ ^ 2) * (2 * ρ) := by
  let f (t : ℝ) := g (t ^ 2) / π
  have he : (closedBall (0 : ℂ) r).indicator (fun q => g (Complex.normSq q) / π) =
      fun q : ℂ => (Iic r).indicator f ‖q‖ := by
    funext q
    simp [Set.indicator, f, Complex.normSq_eq_norm_sq]
  have hv : volume.real (ball (0 : ℂ) 1) = π := by
    simp [measureReal_def, Complex.volume_ball, ENNReal.coe_toReal, NNReal.coe_real_pi]
  have hi : (fun ρ : ℝ => ρ * (Iic r).indicator f ρ) =
      (Iic r).indicator (fun ρ => ρ * f ρ) := by
    funext ρ
    exact (Set.indicator_smul_apply (Iic r) id f ρ).symm
  rw [← integral_indicator measurableSet_closedBall, he,
    integral_fun_norm_addHaar volume ((Iic r).indicator f), Complex.finrank_real_complex, hv]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Nat.reduceSub, pow_one]
  rw [hi, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    intervalIntegral.integral_of_le hr, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun ρ _ => ?_
  dsimp only [f]
  field_simp [Real.pi_ne_zero]

/-- A primitive in squared radius computes the actual area integral
for the period-one convention. -/
theorem integral_radial_derivative_disc (F g : ℝ → ℝ)
    (h : ∀ t, 0 ≤ t → HasDerivAt F (g t) t) (hg : ContinuousOn g (Ici 0))
    (r : ℝ) (hr : 0 ≤ r) :
    (∫ q : ℂ in closedBall 0 r, g (Complex.normSq q) / π) = F (r ^ 2) - F 0 := by
  have hd (ρ : ℝ) :
      HasDerivAt (fun x : ℝ => F (x ^ 2)) (g (ρ ^ 2) * (2 * ρ)) ρ := by
    have hs : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by
      simpa using! (hasDerivAt_id' ρ).pow 2
    exact (h _ (sq_nonneg ρ)).comp (h := fun x : ℝ => x ^ 2) ρ hs
  have hc : ContinuousOn (fun x : ℝ => g (x ^ 2)) (uIcc 0 r) :=
    hg.comp (continuous_id.pow 2).continuousOn (fun x _ => sq_nonneg x)
  rw [integral_radial_density_disc g r hr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.mul (continuous_const.mul continuous_id).continuousOn).intervalIntegrable]
  simp

end Cutting.Degeneration

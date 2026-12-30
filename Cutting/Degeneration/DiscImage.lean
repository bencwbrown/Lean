module

public import Cutting.Degeneration.DiscIntegral
public import Cutting.Degeneration.Radial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Images of round discs under the radial change of variable

Monotonicity and surjectivity identify the whole image disc. In the
period-one convention its standard area is precisely the increase of
the central moment from the centre to the original boundary.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
namespace Cutting.Degeneration

/-- The standard form integrates to half the squared radius. -/
theorem standard_disc_area (r : ℝ) (hr : 0 ≤ r) :
    (∫ _ : ℂ in closedBall 0 r, (2 * Real.pi)⁻¹) = r ^ 2 / 2 := by
  have h := integral_radial_derivative_disc (fun t => t / 2) (fun _ => 1 / 2)
    (fun t _ => (hasDerivAt_id' t).div_const 2) continuousOn_const r hr
  simp only [div_div, zero_div, sub_zero] at h
  simpa only [one_div] using h

variable {ι : Type*} [Fintype ι] [Nonempty ι] {ℓ : ι → ℝ} {c : ι → ℂ}
  (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0)

include hc in
private theorem twice_discArea_nonneg (r : ℝ) : 0 ≤ 2 * discArea ℓ c (r ^ 2) := by
  refine mul_nonneg zero_le_two ?_
  rw [← discArea_zero ℓ c]
  exact (discArea_strictMono ℓ hc).monotoneOn le_rfl (sq_nonneg _) (sq_nonneg _)

include hl hc in
/-- Every point of the new disc has a preimage in the original disc. -/
theorem radialMap_image_closedBall (r : ℝ) (hr : 0 ≤ r) :
    radialMap ℓ c '' closedBall 0 r = closedBall 0 (Real.sqrt (2 * discArea ℓ c (r ^ 2))) := by
  ext x
  obtain ⟨q, rfl⟩ := (radialMap_bijective hl hc).surjective x
  simp only [Set.mem_image, (radialMap_bijective hl hc).injective.eq_iff, exists_eq_right]
  rw [mem_closedBall, mem_closedBall, dist_zero_right, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg q) hr,
    ← sq_le_sq₀ (norm_nonneg (radialMap ℓ c q)) (Real.sqrt_nonneg _),
    Real.sq_sqrt (twice_discArea_nonneg (ℓ := ℓ) hc r),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have hm := radialMap_moment hl hc q
  unfold coordMoment at hm
  rw [show Complex.normSq (radialMap ℓ c q) = 2 * discArea ℓ c (Complex.normSq q) by linarith,
    mul_le_mul_iff_right₀ zero_lt_two,
    (discArea_strictMono ℓ hc).le_iff_le (Complex.normSq_nonneg q) (sq_nonneg _)]

include hl hc in
/-- The standard area of the image of the whole disc is the moment increase. -/
theorem radialMap_image_area (r : ℝ) (hr : 0 ≤ r) :
    (∫ _ : ℂ in radialMap ℓ c '' closedBall 0 r, (2 * Real.pi)⁻¹) =
      discArea ℓ c (r ^ 2) := by
  rw [radialMap_image_closedBall hl hc r hr, standard_disc_area _ (Real.sqrt_nonneg _),
    Real.sq_sqrt (twice_discArea_nonneg (ℓ := ℓ) hc r)]
  ring

end Cutting.Degeneration

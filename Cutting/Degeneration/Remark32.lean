module

public import Cutting.Degeneration.PairReduction
public import Cutting.Degeneration.DiscImage

/-!
# Remark 3.2. Symplectic area and the radial coordinate

The source form is the sum pulled back from the original pairs along
their smooth section. Integrate its coefficient in the oriented real
basis (1, I) against Lebesgue measure on the complex plane.
-/

@[expose] public noncomputable section

open Metric MeasureTheory
open scoped ContDiff Manifold
namespace Cutting.Degeneration

/-- Smooth, closed and nondegenerate real two-form on the complex plane. -/
structure PlaneSymplectic (Ω : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Ω
  closed : extDeriv Ω = 0
  nondegenerate : ∀ q u, (∀ v : ℂ, Ω q ![u, v] = 0) → u = 0

theorem standardForm_symplectic : PlaneSymplectic standardForm :=
  ⟨planeForm_contDiff _ contDiff_const, planeForm_closed _, fun q =>
    planeForm_nondegenerate (fun _ => (2 * Real.pi)⁻¹) q
      (inv_ne_zero (mul_pos zero_lt_two Real.pi_pos).ne')⟩

/-- Oriented integral of a two-form over a planar region. -/
def planeArea (Ω : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ) (D : Set ℂ) : ℝ :=
  ∫ q in D, Ω q ![1, Complex.I]

theorem planeArea_standard (D : Set ℂ) :
    planeArea standardForm D = ∫ _ : ℂ in D, (2 * Real.pi)⁻¹ := by
  simp [planeArea, standardForm_apply, planeDet]

variable {ι : Type*} [Fintype ι] {ℓ : ι → ℝ} {c : ι → ℂ}

theorem centralPairForm_density (hl : ∀ i, ℓ i ≠ 0) (c : ι → ℂ) (q : ℂ) :
    centralPairForm ℓ c q ![1, Complex.I] =
      areaDerivative ℓ c (Complex.normSq q) / Real.pi := by
  simp [centralPairForm_eq hl, reducedForm_apply, planeDet]

theorem centralPairForm_integrableOn (hl : ∀ i, ℓ i ≠ 0) (c : ι → ℂ) (r : ℝ) :
    IntegrableOn (fun q => centralPairForm ℓ c q ![1, Complex.I]) (closedBall 0 r) := by
  simp only [centralPairForm_density hl]
  have h : Continuous (fun q : ℂ => areaDerivative ℓ c (Complex.normSq q) / Real.pi) :=
    continuous_iff_continuousAt.mpr fun q =>
      ((areaDerivative_contDiffAt hl c (Complex.normSq_nonneg q)).continuousAt.comp
        normSq_contDiff.continuous.continuousAt).div_const _
  exact h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- The integral of the original pair forms is exactly the increase in
the sum of the w-moments from the centre to the boundary. -/
theorem centralPairForm_disc (hl : ∀ i, ℓ i ≠ 0) (c : ι → ℂ) (r : ℝ) (hr : 0 ≤ r) :
    planeArea (centralPairForm ℓ c) (closedBall 0 r) = discArea ℓ c (r ^ 2) := by
  simp only [planeArea, centralPairForm_density hl]
  rw [integral_radial_derivative_disc (discArea ℓ c) (areaDerivative ℓ c)
    (fun _ ht => discArea_hasDerivAt hl c ht)
    (fun _ ht => (areaDerivative_contDiffAt hl c ht).continuousAt.continuousWithinAt)
    r hr, discArea_zero, sub_zero]

variable [Nonempty ι] (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0)

include hl hc

theorem centralPairForm_symplectic : PlaneSymplectic (centralPairForm ℓ c) := by
  rw [centralPairForm_eq hl]
  exact ⟨reducedForm_contDiff hl c, reducedForm_closed ℓ c, reducedForm_nondegenerate hl hc⟩

/-- The form on the q-plane comes from the pairs before rescaling. -/
theorem radialMap_pullback_pairs :
    (fun q => (standardForm (radialMap ℓ c q)).compContinuousLinearMap
      (fderiv ℝ (radialMap ℓ c) q)) = centralPairForm ℓ c :=
  (radialMap_pullback hl hc).trans (centralPairForm_eq hl c).symm

/-- The missing simplex coordinate measures the actual area enclosed
by the circle through q, including the degenerate disc at zero. -/
theorem radialMap_moment_area (q : ℂ) :
    coordMoment (radialMap ℓ c q) = planeArea (centralPairForm ℓ c) (closedBall 0 ‖q‖) := by
  rw [centralPairForm_disc hl c _ (norm_nonneg _), Complex.sq_norm, radialMap_moment hl hc]

/-- The circle-equivariant symplectomorphism in Remark 3.2, with its
area formula on every closed disc. No puncture or limiting convention
is needed in the statement. -/
theorem remark32 :
    PlaneSymplectic (centralPairForm ℓ c) ∧ PlaneSymplectic standardForm ∧
    ∃ e : ℂ ≃ₘ[ℝ] ℂ, (∀ q, e q = radialMap ℓ c q) ∧
      (∀ γ : ℂ, Complex.normSq γ = 1 → ∀ q, e (γ * q) = γ * e q) ∧
      (fun q => (standardForm (e q)).compContinuousLinearMap (fderiv ℝ e q)) =
        centralPairForm ℓ c ∧
      (∀ r : ℝ, 0 ≤ r →
        e '' closedBall 0 r = closedBall 0 (Real.sqrt (2 * discArea ℓ c (r ^ 2))) ∧
        planeArea (centralPairForm ℓ c) (closedBall 0 r) = discArea ℓ c (r ^ 2) ∧
        planeArea standardForm (e '' closedBall 0 r) =
          planeArea (centralPairForm ℓ c) (closedBall 0 r)) ∧
      ∀ q, coordMoment (e q) = planeArea (centralPairForm ℓ c) (closedBall 0 ‖q‖) := by
  refine ⟨centralPairForm_symplectic hl hc, standardForm_symplectic,
    radialDiffeomorph hl hc, fun _ => rfl, fun _ hγ => radialMap_equivariant ℓ c hγ,
    radialMap_pullback_pairs hl hc, ?_, radialMap_moment_area hl hc⟩
  intro r hr
  exact ⟨radialMap_image_closedBall hl hc r hr, centralPairForm_disc hl c r hr,
    (planeArea_standard _).trans
      ((radialMap_image_area hl hc r hr).trans (centralPairForm_disc hl c r hr).symm)⟩

end Cutting.Degeneration

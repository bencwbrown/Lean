module

public import Cutting.Degeneration.JointLifts
public import Cutting.Degeneration.CentralReduction

/-!
# Quotient atlases for the two joint levels

A projective coordinate map gives a criterion for smoothness in the
transported atlas. A local lifting criterion for this coordinate map
therefore characterises the smooth maps to the quotient itself.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff
namespace Cutting.Degeneration.Transport

open Hopf

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ}

/-- Read the lifting criterion in the quotient atlas. -/
theorem joint_smooth_iff
    (P : JointOrbit L ℓ d s ≃ₜ Projectivization ℂ (V (Option κ)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → JointOrbit L ℓ d s) (x : E)
    (hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Option κ → ℂ) ∞ (P ∘ f) x ↔ HasJointLift f x) :
    letI := transportAtlas (Option κ → ℂ) P
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Option κ → ℂ) ∞ f x ↔ HasJointLift f x := by
  let _ := transportAtlas (Option κ → ℂ) P
  let e := transportDiffeomorph (Option κ → ℂ) P
  exact (e.contMDiffAt_diffeomorph_comp_iff (f := f) (x := x)
    (I' := 𝓘(ℝ, E)) le_rfl).symm.trans hs

/-- In the two projective atlases the quotient transport is given by
the identity in projective coordinates. -/
theorem endpoint_diffeomorph (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (P : JointOrbit L ℓ d 0 ≃ₜ Projectivization ℂ (V (Option κ))) :
    letI := transportAtlas (Option κ → ℂ) P
    letI := transportAtlas (Option κ → ℂ) ((reducedEndpoint hL h).trans P)
    ∃ e : Diffeomorph 𝓘(ℝ, Option κ → ℂ) 𝓘(ℝ, Option κ → ℂ)
        (JointOrbit L ℓ d 1) (JointOrbit L ℓ d 0) ∞,
      ∀ a, e a = reducedEndpoint hL h a := by
  let _ := transportAtlas (Option κ → ℂ) P
  let _ := transportAtlas (Option κ → ℂ) ((reducedEndpoint hL h).trans P)
  let e₀ := transportDiffeomorph (Option κ → ℂ) P
  let e₁ := transportDiffeomorph (Option κ → ℂ) ((reducedEndpoint hL h).trans P)
  exact ⟨e₁.trans e₀.symm, fun a => P.symm_apply_apply (reducedEndpoint hL h a)⟩

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.JointProjective

/-!
# Smooth sections through prescribed representatives

A chart section chooses one point on each orbit. To pass through any
other representative over the base point, apply one fixed rotation
to the whole section. This preserves smoothness and the projection.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Hopf

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ}

/-- Over every affine chart containing the projected point there is a
smooth section of the joint quotient through the given representative. -/
theorem HasChartSections.through
    {P : JointOrbit L ℓ d s ≃ₜ Projectivization ℂ (V (Option κ))}
    (hp : HasChartSections P) (a : levelAt L ℓ d s) (i : Option (Option κ))
    (hi : P (jointMk a) ∈ chartDomain i) :
    ∃ f : (Option κ → ℂ) → levelAt L ℓ d s,
      (∀ x, ContDiffAt ℝ ∞ (fun y => (f y).val) x) ∧
      (∀ x, P (jointMk (f x)) = chartPoint i x) ∧ f (chartCoord i (P (jointMk a))) = a := by
  obtain ⟨g,hg,he⟩ := hp i
  let w := chartCoord i (P (jointMk a))
  have ha : jointMk (g w) = jointMk a :=
    P.injective ((he w).trans ((affineChart i).left_inv hi))
  obtain ⟨r,γ,hr,hγ,hrot⟩ := (jointMk_eq _ _).mp ha
  refine ⟨fun y => rotateLevel hr hγ hγ (g y), ?_, ?_, Subtype.ext hrot⟩
  · intro x
    exact (rotateAmbient κ r γ γ).contDiff.contDiffAt.comp x (hg x)
  · intro x
    have hs : jointMk (g x) = jointMk (rotateLevel hr hγ hγ (g x)) :=
      (jointMk_eq _ _).mpr ⟨r,γ,hr,hγ,rfl⟩
    exact (congrArg P hs.symm).trans (he x)

end Cutting.Degeneration.Transport

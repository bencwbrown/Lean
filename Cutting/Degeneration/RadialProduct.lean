module

public import Cutting.Degeneration.Remark32
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith

/-!
# The diagonal cutting level at the end of Remark 3.2

Collect y and the transverse U-coordinates in a finite tuple. Changing
only the first coordinate is a smooth equivariant change on the entire
product, intertwining the forms and shifting the moment by the slack.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open Cutting.Hypertoric
namespace Cutting.Degeneration

variable {ι : Type*} [Fintype ι] [Nonempty ι] {ℓ : ι → ℝ} {c : ι → ℂ}
  (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0)
  (κ : Type*) [Fintype κ]

/-- Add the standard forms of all the unchanged complex coordinates. -/
def productPlaneForm (Ω : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ) (p : ℂ × (κ → ℂ)) :
    (ℂ × (κ → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ :=
  (Ω p.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _) +
    ∑ i : κ, (standardForm (p.2 i)).compContinuousLinearMap
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The original moment has the contribution of the pairs in its first slot.
The standard moment has the half squared modulus of the new coordinate. -/
def cuttingMoment (H : ℂ → ℝ) (p : ℂ × (κ → ℂ)) : ℝ :=
  H p.1 + ∑ i, coordMoment (p.2 i)

def radialProduct (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0) :
    (ℂ × (κ → ℂ)) ≃ₘ[ℝ] (ℂ × (κ → ℂ)) where
  toEquiv := (radialDiffeomorph hl hc).toEquiv.prodCongr (Equiv.refl _)
  contMDiff_toFun := ((radialMap_contDiff hl hc).prodMap
    (contDiff_id (E := κ → ℂ))).contMDiff
  contMDiff_invFun := ((radialDiffeomorph hl hc).symm.contDiff.prodMap
    (contDiff_id (E := κ → ℂ))).contMDiff

include hl hc

theorem radialProduct_apply (p : ℂ × (κ → ℂ)) :
    radialProduct κ hl hc p = (radialMap ℓ c p.1, p.2) := rfl

theorem radialProduct_equivariant {γ : ℂ} (hγ : Complex.normSq γ = 1) (p : ℂ × (κ → ℂ)) :
    radialProduct κ hl hc (γ • p) = γ • radialProduct κ hl hc p :=
  Prod.ext (radialMap_equivariant ℓ c hγ p.1) rfl

theorem radialProduct_moment (p : ℂ × (κ → ℂ)) :
    cuttingMoment κ coordMoment (radialProduct κ hl hc p) =
      cuttingMoment κ (centralMoment ℓ c ∘ Complex.normSq) p - realSlack ℓ := by
  rw [radialProduct_apply, cuttingMoment, cuttingMoment]
  simp only [radialMap_moment hl hc, Function.comp_apply, discArea]
  ring

/-- Equality of the two product forms before the last circle reduction. -/
theorem radialProduct_pullback :
    (fun p => (productPlaneForm κ standardForm (radialProduct κ hl hc p)).compContinuousLinearMap
      (fderiv ℝ (radialProduct κ hl hc) p)) = productPlaneForm κ (centralPairForm ℓ c) := by
  funext p
  have hd := HasFDerivAt.prodMap p
    (((radialMap_contDiff hl hc).differentiable (by simp) p.1).hasFDerivAt)
    (hasFDerivAt_id (𝕜 := ℝ) p.2)
  have he : fderiv ℝ (radialProduct κ hl hc) p =
      (fderiv ℝ (radialMap ℓ c) p.1).prodMap (ContinuousLinearMap.id ℝ (κ → ℂ)) :=
    hd.fderiv
  apply ContinuousAlternatingMap.ext
  intro v
  rw [he, ← radialMap_pullback_pairs hl hc, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  unfold productPlaneForm
  rw [add_apply, add_apply, sum_apply, sum_apply]
  rfl

/-- The equivariant diffeomorphism restricts to a bijection of the full
cutting levels and the target level is positive for a regular x. -/
theorem radialProduct_levels {d : ℝ} (hd : realSlack ℓ < d) :
    0 < d - realSlack ℓ ∧
    Set.BijOn (radialProduct κ hl hc)
      {p | cuttingMoment κ (centralMoment ℓ c ∘ Complex.normSq) p = d}
      {p | cuttingMoment κ coordMoment p = d - realSlack ℓ} := by
  have he (p) : cuttingMoment κ coordMoment (radialProduct κ hl hc p) = d - realSlack ℓ ↔
      cuttingMoment κ (centralMoment ℓ c ∘ Complex.normSq) p = d := by
    rw [radialProduct_moment, sub_left_inj]
  refine ⟨sub_pos.mpr hd, fun p hp => (he p).mpr hp,
    (radialProduct κ hl hc).injective.injOn, ?_⟩
  intro p hp
  obtain ⟨q, rfl⟩ := (radialProduct κ hl hc).surjective p
  exact ⟨q, (he q).mp hp, rfl⟩

end Cutting.Degeneration

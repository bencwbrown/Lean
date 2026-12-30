module

public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Smooth sections of alternating forms on tangent spaces

A form pulled back by inverse charts is expressed in the inverse
tangent trivialisations. Smoothness of these coefficients therefore
gives a smooth section of the bundle of alternating maps.
-/

@[expose] public noncomputable section

open Bundle Filter Topology FiberBundle Set
open scoped ContDiff Manifold Bundle
namespace Cutting.Degeneration.Transport

variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M] {k : ℕ}

local notation "𝓜" => 𝓘(ℝ,F)
local notation "𝓐" => (F [⋀^Fin k]→L[ℝ] ℝ)
local notation "T" => TangentSpace 𝓘(ℝ,F)
local notation "𝓔" => (fun x : M => T x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Smoothness as a section of the bundle of real-valued alternating maps. -/
def SmoothTangentForm (Ω : ∀ x : M, T x [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ,𝓐)) ∞ (fun x => TotalSpace.mk' 𝓐 (E := 𝓔) x (Ω x))

private theorem tangent_in_coordinates (Ω : ∀ x : M, T x [⋀^Fin k]→L[ℝ] ℝ)
    (x : M) (z : F) (hz : z ∈ (chartAt F x).target) :
    ContinuousAlternatingMap.inCoordinates (E₁ := T) (E₂ := Trivial M ℝ) F ℝ
      x ((chartAt F x).symm z) x ((chartAt F x).symm z) (Ω ((chartAt F x).symm z)) =
    (Ω ((chartAt F x).symm z)).compContinuousLinearMap
      (mfderiv 𝓜 𝓜 (chartAt F x).symm z) := by
  let e := chartAt F x
  have hi : (trivializationAt ℝ (Trivial M ℝ) x).continuousLinearMapAt ℝ (e.symm z) =
      ContinuousLinearMap.id ℝ ℝ :=
    Trivial.continuousLinearMapAt_trivialization ℝ M ℝ _
  have hd : (trivializationAt F (TangentSpace 𝓜) x).symmL ℝ (e.symm z) =
      mfderiv 𝓜 𝓜 e.symm z := by
    rw [TangentBundle.symmL_trivializationAt (e.map_target hz)]
    rw [show range 𝓜 = univ by simp, mfderivWithin_univ]
    change mfderiv 𝓜 𝓜 e.symm (e (e.symm z)) = _
    rw [e.right_inv hz]
  unfold ContinuousAlternatingMap.inCoordinates
  rw [hi,hd]
  rfl

theorem smooth_tangent_form (Ω : ∀ x : M, T x [⋀^Fin k]→L[ℝ] ℝ)
    (h : ∀ x : M, ContDiffAt ℝ ∞ (fun z : F =>
      (Ω ((chartAt F x).symm z)).compContinuousLinearMap
        (mfderiv 𝓜 𝓜 (chartAt F x).symm z)) (chartAt F x x)) :
    SmoothTangentForm Ω := by
  intro x
  apply (contMDiffAt_continuousAlternatingMap_bundle
    (E₁ := T) (E₂ := Trivial M ℝ) (F₁ := F) (F₂ := ℝ)
    (fun x => TotalSpace.mk' 𝓐 (E := 𝓔) x (Ω x))).mpr
  refine ⟨contMDiffAt_id,contMDiffAt_iff_source.mpr ?_⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply (h x).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [(chartAt F x).open_target.eventually_mem
    ((chartAt F x).map_source (mem_chart_source F x))] with z hz
  exact tangent_in_coordinates Ω x z hz

/-- Evaluating a smooth form on smooth vector fields gives a smooth real function. -/
theorem SmoothTangentForm.apply {Ω : ∀ x : M, T x [⋀^Fin k]→L[ℝ] ℝ}
    (h : SmoothTangentForm Ω) {v : Fin k → ∀ x : M, T x}
    (hv : ∀ i, ContMDiff 𝓜 ((𝓜).prod 𝓜) ∞
      (fun x => TotalSpace.mk' F (E := T) x (v i x))) :
    ContMDiff 𝓜 𝓘(ℝ,ℝ) ∞ (fun x => Ω x (fun i => v i x)) := by
  have hh := ContMDiff.continuousAlternatingMap_bundle_apply (b := @id M) (ϕ := Ω)
    (E₁ := T) (E₂ := Trivial M ℝ) (F₁ := F) (F₂ := ℝ) (v := v) h hv
  intro x
  exact (Bundle.contMDiffAt_totalSpace_iff.mp (hh x)).2

end Cutting.Degeneration.Transport

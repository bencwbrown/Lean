module

public import Cutting.Degeneration.CutEndpoint
public import Cutting.Degeneration.CutMoments

/-!
# Continuous descent at singular residual values

The input is equivariance at positive parameters. Uniqueness of
limits extends the orbit identities across zero. The quotient topology
then gives continuity of the map and its retained moment coordinates.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

open Set Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {c : ι → ℂ} {p : Ambient ι κ} {t d : ℝ}
variable {A : Set (ι → ℝ)} {F : ℝ → cutLocus L A d 1 → Ambient ι κ}

def RespectsCut (K : Subgroup (ι → Circle))
    (F : ℝ → cutLocus L A d 1 → Ambient ι κ) : Prop :=
  ∀ (x y : cutLocus L A d 1) (r : ι → Circle), r ∈ K → ∀ γ : Circle,
    rotateAmbient κ (fun i => r i) γ γ x.val = y.val → ∀ t ∈ Ioc (0 : ℝ) 1,
    rotateAmbient κ (fun i => r i) γ γ (F t x) = F t y

/-- The map and its moment identity are on the whole quotient.
Surjectivity follows whenever the image upstairs is all of the
central cut level. This last condition has separate criteria. -/
theorem CutFlow.descends (H : CutFlow L A d F) (hL : Function.Injective L)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) (K : Subgroup (ι → Circle))
    (hK : RespectsCut K F) :
    ∃ f : CutOrbit L A d 1 K → CutOrbit L A d 0 K,
      Continuous f ∧ (∀ a, f (cutMk K a) = cutMk K (H.toCentral hL haxis hc a)) ∧
      Continuous (cutMomentMap L A d K ∘ f) ∧
      (∀ a, cutMomentMap L A d K (f (cutMk K a)) = limitMoments F a) ∧
      (∀ a, (cutMomentMap L A d K (f (cutMk K a))).2 none = coordMoment a.val.2.2.2.2) ∧
      (Function.Surjective (H.toCentral hL haxis hc) → Function.Surjective f) := by
  have he := H.extension hL haxis hc
  obtain ⟨f,hf,hm,hs⟩ := descend_cut K (H.toCentral hL haxis hc)
    (H.continuous_toCentral hL haxis hc) fun x y r hr γ hxy =>
      he.equivariant x y (rotateAmbient κ (fun i => r i) γ γ)
        (rotateAmbient κ (fun i => r i) γ γ).continuous (hK x y r hr γ hxy)
  refine ⟨f,hf,hm,(continuous_cutMomentMap L A d K).comp hf,?_,?_,hs⟩
  · intro a
    rw [hm,cutMomentMap_mk,limitMoments,H.start,(H.preserves hL haxis hc a).1]
    rfl
  · intro a
    rw [hm,cutMomentMap_mk]
    exact (H.preserves hL haxis hc a).2

/-- On the outer face we can supply the flow itself, for an arbitrary
set of balances supported there. -/
def outerPaths (t : ℝ) (x : cutLocus L A d 1) : Ambient ι κ := ((t : ℂ),x.val.2)

theorem outer_cut_flow (hA : ∀ ℓ ∈ A, realSlack ℓ = d) :
    CutFlow L A d (outerPaths (L := L) (A := A) (d := d)) where
  start x := Prod.ext x.property.1.2.symm rfl
  family_mem x t _ := (boundaryPath_mem (hA _ x.property.2)
    (L := L) ⟨x.val,x.property.1⟩ t).1.1
  parameter _ _ _ := rfl
  derivative x t _ := boundaryPath_deriv (hA _ x.property.2) (L := L) ⟨x.val,x.property.1⟩ t
  continuous := ((Complex.continuous_ofReal.comp continuous_fst).prodMk
    (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd))).continuousOn

theorem outer_respects_cut (K : Subgroup (ι → Circle)) :
    RespectsCut K (outerPaths (L := L) (A := A) (d := d)) := by
  intro x y r _ γ hxy t _
  have hs := congrArg Prod.snd hxy
  exact Prod.ext rfl hs

/-- The induced map on this singular part of the cut is onto, with
no positive-time hypothesis. -/
theorem outer_quotient_onto (hL : Function.Injective L) (haxis : L (1,0) = c)
    (hc : ∀ i, c i ≠ 0) (hA : ∀ ℓ ∈ A, realSlack ℓ = d) (K : Subgroup (ι → Circle)) :
    ∃ f : CutOrbit L A d 1 K → CutOrbit L A d 0 K, Continuous f ∧ Function.Surjective f ∧
      ∀ a, cutMomentMap L A d K (f (cutMk K a)) = (balance a.val,tailMoment a.val) := by
  let H := outer_cut_flow (L := L) hA
  obtain ⟨f,hf,_,_,hm,_,hs⟩ := H.descends hL haxis hc K (outer_respects_cut K)
  have he (x : cutLocus L A d 1) : endpoint outerPaths x = outerPaths 0 x :=
    boundary_endpoint (L := L) (ℓ := balance x.val) (d := d) ⟨x.val,x.property.1⟩
  refine ⟨f,hf,hs ?_,?_⟩
  · intro y
    let b : levelAt L (balance y.val) d 0 := ⟨y.val,y.property.1⟩
    obtain ⟨a,ha⟩ := boundaryPath_surjective (hA _ y.property.2) 0 b
    have hm' : a.val ∈ cutLocus L A d 1 := by
      simp only [cutLocus,mem_ofPred_eq,a.property.1.2.1]
      exact ⟨a.property,y.property.2⟩
    exact ⟨⟨a.val,hm'⟩,Subtype.ext ((he _).trans ha)⟩
  · intro a
    rw [hm,limitMoments,he,H.start]
    rfl

end Cutting.Degeneration.Transport

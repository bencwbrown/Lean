module

public import Cutting.Degeneration.SourceAction
public import Cutting.Degeneration.RegularTurn

/-!
# Smooth representatives for the source action

The endpoint obtained by the singular limit equals the regular
transport wherever the balance is regular. Thus the conjugated action
upstairs represents the effective action on the dense open quotient.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ} {c : ι → ℂ}
variable {K : Subgroup (ι → Circle)} {F : ℝ → cutLocus L A d 1 → Ambient ι κ}
variable {H : CutFlow L A d F} {f : CutOrbit L A d 1 K → CutOrbit L A d 0 K}
variable {hL : Function.Injective L} {haxis : L (1,0) = c} {hc : ∀ i, c i ≠ 0}
variable [Nonempty ι] (h : CutTransport hL haxis hc K H f)


def regularRep (x : regularLocus L d 1) (hx : balance x.val ∈ A) :
    cutLocus L A d 1 := ⟨x.val,x.property.1,hx⟩

namespace CutTransport

omit [Nonempty ι] in
theorem representative_transfer (H : CutFlow L A d F) (hL : Function.Injective L)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
    (x : regularLocus L d 1) (hx : balance x.val ∈ A) :
    (H.toCentral hL haxis hc (regularRep x hx)).val = (transfer hL d x).val := by
  let a : levelAt L (balance x.val) d 1 := ⟨x.val,x.property.1⟩
  have ht := (moveRegular_spec hL d (s := 1) (r := 0)
    ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ x).1
  rw [sub_zero] at ht
  exact (H.positive.agrees hL x.property.2 _ a (H.start _)).trans
    ((regularEndpoint_spec hL x.property.2 a).unique hL ht)

include h

theorem representative_moments (x : regularLocus L d 1) (hx : balance x.val ∈ A) :
    cutMomentMap L A d K (f (cutMk K (regularRep x hx))) = commonMoments hL d x := by
  rw [h.represents,cutMomentMap_mk,representative_transfer,transfer_balance]
  rfl

variable (e : sourceInterior f ≃ₜ centralOpenOrbit L A d K)
  (he : ∀ x, (e x).val = f x.val)
include he

theorem representative_turn (θ : CentralPhases ι κ) (x : regularLocus L d 1)
    (hx : balance x.val ∈ A) (ho : cutMk K (regularRep x hx) ∈ sourceInterior f) :
    (sourceTurn e (QuotientGroup.mk θ.1,θ.2) ⟨_,ho⟩).val =
      cutMk K (regularRep (regularTurn hL d θ x) ((regularTurn_balance hL d θ x).symm ▸ hx)) := by
  let y := regularTurn hL d θ x
  have hy : balance y.val ∈ A := (regularTurn_balance hL d θ x).symm ▸ hx
  let u : sourceInterior f := ⟨_,ho⟩
  let v := cutMk K (regularRep y hy)
  have hv : f v = centralTurnOrbit K θ (f u.val) := by
    change f (cutMk K (regularRep y hy)) =
      centralTurnOrbit K θ (f (cutMk K (regularRep x hx)))
    rw [h.represents,h.represents,centralTurnOrbit_mk]
    apply congrArg (cutMk K)
    apply Subtype.ext
    change (H.toCentral hL haxis hc (regularRep y hy)).val =
      centralTurnAmbient θ (H.toCentral hL haxis hc (regularRep x hx)).val
    rw [representative_transfer,representative_transfer]
    exact transfer_regularTurn hL d θ x
  have hm : v ∈ sourceInterior f := by
    change f v ∈ centralOpenOrbit L A d K
    rw [hv]
    exact centralTurnOrbit_mem K θ u.property
  have heq : sourceTurn e (QuotientGroup.mk θ.1,θ.2) u = ⟨v,hm⟩ := by
    apply e.injective
    apply Subtype.ext
    rw [he,he,sourceTurn_conjugate e he]
    exact hv.symm
  exact congrArg Subtype.val heq

end CutTransport

end Cutting.Degeneration.Transport

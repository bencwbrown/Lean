module

public import Cutting.Degeneration.CentralOpenOrbit
public import Cutting.Degeneration.RegularCutDensity
public import Cutting.Degeneration.RegularCutHomeo
public import Cutting.Degeneration.CutTransport

/-!
# A single dense open subset of the source quotient

First move off the arrangement walls at time one. Then use the
homeomorphism over regular balances to pull back the central open
orbit. Surjectivity alone would not imply density of its inverse image.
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
variable (hA : IsCompact (A ∩ {ℓ | realSlack ℓ ≤ d}))
  (hr : WallRank L (A ∩ {ℓ | realSlack ℓ ≤ d}))

def sourceInterior (f : CutOrbit L A d 1 K → CutOrbit L A d 0 K) :=
  f ⁻¹' centralOpenOrbit L A d K

namespace CutTransport

include h

theorem sourceInterior_open : IsOpen (sourceInterior f) :=
  (isOpen_centralOpenOrbit L A d K).preimage h.continuous

theorem sourceInterior_regular : sourceInterior f ⊆ regularCut L A d 1 K := by
  rw [← H.regularCut_preimage hL haxis hc K h.represents]
  exact preimage_mono (centralOpenOrbit_subset_regularCut L A d K)

theorem sourceInterior_mk (x : cutLocus L A d 1) :
    cutMk K x ∈ sourceInterior f ↔ (H.toCentral hL haxis hc x).val ∈ centralInterior L A d := by
  rw [sourceInterior,mem_preimage,h.represents,cutMk_mem_centralOpenOrbit]

include hA hr

theorem sourceInterior_dense (hv : Convex ℝ A) (he : ∃ ℓ ∈ A, RegularLevel ℓ d) :
    Dense (sourceInterior f) := by
  have hu := cutFlow_unique hL hA hr
  have hd := dense_regularCut K (regular_cut_dense L hv he)
  have hclosed := H.descended_isClosedMap hL hu haxis hc hA K h.represents
  have hsub : centralOpenOrbit L A d K ⊆ f '' closure (sourceInterior f) := by
    intro y hy
    obtain ⟨x,rfl⟩ := h.onto y
    exact ⟨x,subset_closure (show x ∈ sourceInterior f from hy),rfl⟩
  have him := closure_minimal hsub (hclosed _ isClosed_closure)
  have hreg : regularCut L A d 1 K ⊆ closure (sourceInterior f) := by
    intro x hx
    have hy : f x ∈ regularCut L A d 0 K := by
      rwa [← mem_preimage, H.regularCut_preimage hL haxis hc K h.represents]
    obtain ⟨z,hz,heq⟩ := him (regularCut_subset_closure_centralOpenOrbit hL haxis hc K hy)
    have hz' : z ∈ regularCut L A d 1 K := by
      rwa [← H.regularCut_preimage hL haxis hc K h.represents,mem_preimage,heq]
    rwa [← H.regularCut_injOn hL hu haxis hc K h.represents hz' hx heq]
  exact fun x => closure_minimal hreg isClosed_closure (hd x)

theorem interior_homeomorph :
    ∃ e : sourceInterior f ≃ₜ centralOpenOrbit L A d K, ∀ x, (e x).val = f x.val := by
  have hu := cutFlow_unique hL hA hr
  let S := centralOpenOrbit L A d K
  have hcl := H.descended_isClosedMap hL hu haxis hc hA K h.represents
  have hb : Function.Bijective (S.restrictPreimage f) := by
    constructor
    · intro x y he
      exact Subtype.ext (H.regularCut_injOn hL hu haxis hc K h.represents
        (h.sourceInterior_regular x.property) (h.sourceInterior_regular y.property)
        (congrArg Subtype.val he))
    · intro y
      obtain ⟨x,hx⟩ := h.onto y.val
      have hm : f x ∈ S := by rw [hx]; exact y.property
      exact ⟨⟨x,hm⟩,Subtype.ext hx⟩
  exact ⟨(Equiv.ofBijective _ hb).toHomeomorphOfContinuousClosed h.continuous.restrictPreimage
    (IsClosedMap.restrictPreimage hcl S),fun _ => rfl⟩

end CutTransport

end Cutting.Degeneration.Transport

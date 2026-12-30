module

public import Cutting.Degeneration.WallInverse
public import Cutting.Degeneration.CutActions
public import Cutting.Degeneration.CutImage
public import Cutting.Degeneration.WallProductRank
public import Cutting.Degeneration.RegularIntegrable

/-!
# The continuous surjection in Theorem 3.1

We work on the split cut quotient. Only the admissible balances need
be compact and satisfy the original rank condition. No positive-time
flow, equivariance or density of regular values is assumed.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d s t T : ℝ}
variable {p : Ambient ι κ}
variable {F : ℝ → cutLocus L A d 1 → Ambient ι κ} {c : ι → ℂ}

open Hopf

/-- Inclusion of a fixed level before taking the quotient. -/
def cutInclusion {ℓ : ι → ℝ} (hℓ : ℓ ∈ A) (a : levelAt L ℓ d t) :
    cutLocus L A d t := by
  refine ⟨a.val,?_⟩
  simp only [cutLocus,mem_ofPred_eq,a.property.1.2.1]
  exact ⟨a.property,hℓ⟩

variable [Nonempty ι]

/-- The global map is specified on representatives. This records the
identification with the regular reductions, including the boundary
faces of each simplex, for the very same map. -/
structure CutTransport (hL : Function.Injective L) (haxis : L (1,0) = c)
    (hc : ∀ i, c i ≠ 0) (K : Subgroup (ι → Circle))
    (H : CutFlow L A d F) (f : CutOrbit L A d 1 K → CutOrbit L A d 0 K) : Prop where
  continuous : Continuous f
  onto : Function.Surjective f
  represents : ∀ x, f (cutMk K x) = cutMk K (H.toCentral hL haxis hc x)
  equivariant : ∀ θ x, f (rotateCutOrbit K θ x) = rotateCutOrbit K θ (f x)
  moments : Continuous (cutMomentMap L A d K ∘ f)
  balance_eq : ∀ x, (cutMomentMap L A d K (f (cutMk K x))).1 = balance x.val
  auxiliary : ∀ x, (cutMomentMap L A d K (f (cutMk K x))).2 none = coordMoment x.val.2.2.2.2
  image : range (cutMomentMap L A d K ∘ f) =
    {p | p.1 ∈ A ∧ p.2 ∈ momentSimplex (Option κ) (d - realSlack p.1)}
  regular : ∀ {ℓ : ι → ℝ} (hℓ : ℓ ∈ A) (h : RegularLevel ℓ d) (a : levelAt L ℓ d 1),
    (H.toCentral hL haxis hc (cutInclusion hℓ a)).val = (regularEndpoint hL h a).val ∧
    cutMomentMap L A d K (f (cutMk K (cutInclusion hℓ a))) =
      (ℓ,reducedMoments hL h haxis hc (jointMk a))

variable (hL : Function.Injective L)
  (hA : IsCompact (A ∩ {ℓ | realSlack ℓ ≤ d}))
  (hr : WallRank L (A ∩ {ℓ | realSlack ℓ ≤ d}))

include hA hr in
theorem CutFlow.quotient_transport (H : CutFlow L A d F)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) (K : Subgroup (ι → Circle)) :
    ∃ f, CutTransport hL haxis hc K H f := by
  have hu := cutFlow_unique hL hA hr
  obtain ⟨f,hf,hm,hc',_,hy,hs⟩ := H.descends hL haxis hc K (H.respects hL hu K)
  have ho := hs (H.central_onto hL hA hr haxis hc)
  refine ⟨f,hf,ho,hm,H.descended_rotate hL hu haxis hc K hm,hc',?_,hy,?_,?_⟩
  · intro x
    rw [hm,cutMomentMap_mk]
    exact (H.preserves hL haxis hc x).1
  · rw [range_comp, ho.range_eq, image_univ,cutMomentMap_range A d K haxis hc]
  · intro ℓ hℓ h a
    have he := H.positive.agrees hL h (cutInclusion hℓ a) a (H.start _)
    refine ⟨he,?_⟩
    rw [hm,cutMomentMap_mk,show (H.toCentral hL haxis hc (cutInclusion hℓ a)).val =
      (regularEndpoint hL h a).val from he, (regularEndpoint hL h a).property.1.2.1,
      ← commonMoments_level hL h a]
    exact (regularIntegrableSystem hL h haxis hc).restriction a

include hA hr in
/-- Existence of one transport on the entire cut, with reversibility
on every strictly positive fibre and the full central image at zero. -/
theorem cut_transport (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
    (K : Subgroup (ι → Circle)) :
    ∃ F, ∃ H : CutFlow L A d F,
      (∀ t ∈ Ioc (0 : ℝ) 1, ∃ e : cutLocus L A d 1 ≃ₜ cutLocus L A d t,
        ∀ x, (e x).val = F t x) ∧
      Function.Surjective (H.toCentral hL haxis hc) ∧
      ∃ f, CutTransport hL haxis hc K H f := by
  obtain ⟨F,H⟩ := cutFlow_exists hL hA hr
  exact ⟨F,H,fun _ ht => H.positive_homeomorph hL hA hr ht,
    H.central_onto hL hA hr haxis hc,H.quotient_transport hL hA hr haxis hc K⟩

end Cutting.Degeneration.Transport

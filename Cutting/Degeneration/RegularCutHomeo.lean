module

public import Cutting.Degeneration.RegularCut
public import Mathlib.Topology.LocalAtTarget

/-!
# A homeomorphism over the union of regular balances

The endpoint is closed upstairs by compactness. Equivariance makes
the image of a union of orbits another union of orbits, so the
descended map is closed as well. This argument does not require the
quotient itself to be Hausdorff.

The known inverse on each regular level proves bijectivity over all
regular balances. Restricting a closed map over an arbitrary subset
of its target preserves closedness. In particular, the inverses on
the individual levels fit together continuously as the balance varies.
-/

@[expose] public noncomputable section

open Set Cutting.Hypertoric

namespace Cutting.Degeneration.Transport.CutFlow

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ}
variable {F : ℝ → cutLocus L A d 1 → Ambient ι κ} {c : ι → ℂ}
variable (H : CutFlow L A d F) (hL : Function.Injective L)
  (hu : CutUnique L A d) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
  (hA : IsCompact (A ∩ {ℓ | realSlack ℓ ≤ d})) (K : Subgroup (ι → Circle))
  {f : CutOrbit L A d 1 K → CutOrbit L A d 0 K}
  (hf : Continuous f) (hm : ∀ a, f (cutMk K a) = cutMk K (H.toCentral hL haxis hc a))

/-- Equality of endpoints at a regular balance determines the starting
point, before dividing by the phase subgroup. -/
theorem toCentral_injective_regular {x y : cutLocus L A d 1}
    (hy : RegularLevel (balance y.val) d)
    (he : H.toCentral hL haxis hc x = H.toCentral hL haxis hc y) : x = y := by
  have hb : balance x.val = balance y.val := by
    rw [← (H.preserves hL haxis hc x).1, he, (H.preserves hL haxis hc y).1]
  let a : levelAt L (balance y.val) d 1 := ⟨x.val, by rw [← hb]; exact x.property.1⟩
  let b : levelAt L (balance y.val) d 1 := ⟨y.val, y.property.1⟩
  have ha := H.positive.agrees hL hy x a (H.start x)
  have hb' := H.positive.agrees hL hy y b (H.start y)
  have hab : regularEndpoint hL hy a = regularEndpoint hL hy b :=
    Subtype.ext (ha.symm.trans ((congrArg Subtype.val he).trans hb'))
  have hv := congrArg Subtype.val ((regularEndpoint hL hy).injective hab)
  exact Subtype.ext hv

include hm

theorem descended_balance (u : CutOrbit L A d 1 K) :
    cutBalance K (f u) = cutBalance K u := by
  obtain ⟨x, rfl⟩ := cutMk_surjective K u
  rw [hm]
  exact (H.preserves hL haxis hc x).1

theorem regularCut_preimage :
    f ⁻¹' regularCut L A d 0 K = regularCut L A d 1 K := by
  ext u
  simp only [mem_preimage, regularCut, mem_ofPred_eq, H.descended_balance hL haxis hc K hm]

theorem regularCut_surjOn : SurjOn f (regularCut L A d 1 K) (regularCut L A d 0 K) := by
  intro v hv
  obtain ⟨y, rfl⟩ := cutMk_surjective K v
  obtain ⟨x, hx⟩ := H.in_range hL haxis hc y (.inl hv)
  have he : f (cutMk K x) = cutMk K y := by rw [hm, hx]
  refine ⟨cutMk K x, ?_, he⟩
  rw [← H.regularCut_preimage hL haxis hc K hm, mem_preimage, he]
  exact hv

include hu

theorem regularCut_injOn : InjOn f (regularCut L A d 1 K) := by
  intro u _ v hv he
  obtain ⟨x, rfl⟩ := cutMk_surjective K u
  obtain ⟨y, rfl⟩ := cutMk_surjective K v
  rw [hm, hm] at he
  obtain ⟨r, hr, γ, hxy⟩ := (cutMk_eq K _ _).mp he
  let θ : CutPhases ι := (r, γ, γ)
  have hy : H.toCentral hL haxis hc (phaseCut θ x) = H.toCentral hL haxis hc y :=
    (H.toCentral_rotate hL hu haxis hc (fun i => Circle.normSq_coe (r i))
      (Circle.normSq_coe γ) (Circle.normSq_coe γ) x).symm.trans (Subtype.ext hxy)
  have hx := H.toCentral_injective_regular hL haxis hc hv hy
  exact (cutMk_eq K _ _).mpr ⟨r, hr, γ, congrArg Subtype.val hx⟩

include hA

theorem descended_isClosedMap : IsClosedMap f := by
  let _ : CompactSpace (cutLocus L A d 1) :=
    isCompact_iff_compactSpace.mp (cutLocus_compact_of_slack hL hA 1)
  intro S hS
  apply (cutMk_isQuotientMap K).isCoinducing.isClosed_preimage.mp
  have hi : cutMk K ⁻¹' (f '' S) = H.toCentral hL haxis hc '' (cutMk K ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨u, hs, he⟩
      obtain ⟨x, rfl⟩ := cutMk_surjective K u
      rw [hm] at he
      obtain ⟨r, hr, γ, hxy⟩ := (cutMk_eq K _ _).mp he
      refine ⟨phaseCut (r, γ, γ) x, ?_, ?_⟩
      · rw [mem_preimage, ← rotateCutOrbit_mk, rotateCutOrbit_trivial K hr]
        exact hs
      · exact (H.toCentral_rotate hL hu haxis hc (fun i => Circle.normSq_coe (r i))
          (Circle.normSq_coe γ) (Circle.normSq_coe γ) x).symm.trans (Subtype.ext hxy)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨cutMk K x, hx, hm x⟩
  rw [hi]
  exact (H.continuous_toCentral hL haxis hc).isClosedMap _ (hS.preimage (continuous_cutMk K))

/-- The very same map supplied by `CutFlow.descends` identifies the two
open regular loci homeomorphically. -/
def regularCutHomeo (H : CutFlow L A d F) (hL : Function.Injective L)
    (hu : CutUnique L A d) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
    (hA : IsCompact (A ∩ {ℓ | realSlack ℓ ≤ d})) (K : Subgroup (ι → Circle))
    {f : CutOrbit L A d 1 K → CutOrbit L A d 0 K}
    (hf : Continuous f) (hm : ∀ a, f (cutMk K a) = cutMk K (H.toCentral hL haxis hc a)) :
    regularCut L A d 1 K ≃ₜ regularCut L A d 0 K := by
  have hp := H.regularCut_preimage hL haxis hc K hm
  let S := regularCut L A d 0 K
  have hb : Function.Bijective (S.restrictPreimage f) := by
    constructor
    · intro x y h
      have hx : x.val ∈ regularCut L A d 1 K := by rw [← hp]; exact x.property
      have hy : y.val ∈ regularCut L A d 1 K := by rw [← hp]; exact y.property
      exact Subtype.ext (H.regularCut_injOn hL hu haxis hc K hm hx hy (congrArg Subtype.val h))
    · intro y
      obtain ⟨x, _, hx⟩ := H.regularCut_surjOn hL haxis hc K hm y.property
      have hm' : f x ∈ S := by rw [hx]; exact y.property
      exact ⟨⟨x, hm'⟩, Subtype.ext hx⟩
  have hcl := H.descended_isClosedMap hL hu haxis hc hA K hm
  exact (Homeomorph.setCongr hp.symm).trans
    ((Equiv.ofBijective _ hb).toHomeomorphOfContinuousClosed hf.restrictPreimage
      (IsClosedMap.restrictPreimage hcl S))

theorem regularCutHomeo_apply (x : regularCut L A d 1 K) :
    (H.regularCutHomeo hL hu haxis hc hA K hf hm x).val = f x.val := rfl

end Cutting.Degeneration.Transport.CutFlow

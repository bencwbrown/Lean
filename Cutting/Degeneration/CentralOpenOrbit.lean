module

public import Cutting.Degeneration.CentralInterior
public import Cutting.Degeneration.RegularCut

/-!
# The regular open orbit after cutting

Products, transverse coordinates and the auxiliary coordinate transform
by phases. Their nonvanishing therefore defines a saturated open set
upstairs. The projective approximation at each regular balance descends
to the cut for any choice of the subgroup K.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Set

variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ} {c : ι → ℂ}

def centralOpenOrbit (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d : ℝ)
    (K : Subgroup (ι → Circle)) : Set (CutOrbit L A d 0 K) :=
  cutMk K '' {x : cutLocus L A d 0 | x.val ∈ centralInterior L A d}

private theorem phaseCut_preserves_interior (θ : CutPhases ι) (x : cutLocus L A d 0)
    (h : x.val ∈ centralInterior L A d) :
    (phaseCut θ x).val ∈ centralInterior L A d := by
  have hb : balance (phaseCut θ x).val = balance x.val :=
    (rotateAmbient_mem_levelAt (fun i => Circle.normSq_coe (θ.1 i))
      (Circle.normSq_coe θ.2.1) (Circle.normSq_coe θ.2.2) x.property.1).1.2.1
  obtain ⟨_,hr,hp,hy,hu⟩ := h
  refine ⟨(phaseCut θ x).property,hb.symm ▸ hr,fun i => ?_,?_,fun j => ?_⟩
  · change (θ.1 i : ℂ) * x.val.2.1 i * ((θ.2.1 : ℂ) / θ.1 i * x.val.2.2.1 i) ≠ 0
    rw [mul_mul_mul_comm,mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
    exact mul_ne_zero (Circle.coe_ne_zero _) (hp i)
  · exact mul_ne_zero (Circle.coe_ne_zero θ.2.2) hy
  · exact mul_ne_zero (Circle.coe_ne_zero θ.2.1) (hu j)

theorem cutMk_mem_centralOpenOrbit (K : Subgroup (ι → Circle)) (x : cutLocus L A d 0) :
    cutMk K x ∈ centralOpenOrbit L A d K ↔ x.val ∈ centralInterior L A d := by
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨r,_,γ,he⟩ := (cutMk_eq K y x).mp h
    have hxy : phaseCut (r,γ,γ) y = x := Subtype.ext he
    exact hxy ▸ phaseCut_preserves_interior (r,γ,γ) y hy
  · exact fun hx => ⟨x,hx,rfl⟩

theorem isOpen_centralOpenOrbit (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d : ℝ)
    (K : Subgroup (ι → Circle)) : IsOpen (centralOpenOrbit L A d K) := by
  obtain ⟨U,hU,he⟩ := centralInterior_open L A d
  apply (cutMk_isQuotientMap K).isOpen_preimage.mp
  have hs : cutMk K ⁻¹' centralOpenOrbit L A d K = Subtype.val ⁻¹' U := by
    ext x
    rw [mem_preimage,cutMk_mem_centralOpenOrbit,he]
    exact ⟨fun h => h.2,fun h => ⟨x.property,h⟩⟩
  rw [hs]
  exact hU.preimage continuous_subtypeVal

theorem centralOpenOrbit_subset_regularCut (L : Axis κ →L[ℂ] (ι → ℂ))
    (A : Set (ι → ℝ)) (d : ℝ) (K : Subgroup (ι → Circle)) :
    centralOpenOrbit L A d K ⊆ regularCut L A d 0 K := by
  rintro _ ⟨x,hx,rfl⟩
  exact (cutMk_mem_regularCut K x).mpr hx.2.1

theorem regularCut_subset_closure_centralOpenOrbit [Nonempty ι]
    (hL : Function.Injective L) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
    (K : Subgroup (ι → Circle)) :
    regularCut L A d 0 K ⊆ closure (centralOpenOrbit L A d K) := by
  intro u hu
  obtain ⟨x,rfl⟩ := cutMk_surjective K u
  apply mem_closure_image (continuous_cutMk K).continuousAt
  apply closure_subtype.mpr
  refine closure_mono ?_ (mem_closure_centralInterior hL haxis hc x.property
    ((cutMk_mem_regularCut K x).mp hu))
  exact fun p hp => ⟨⟨p,hp.1⟩,hp,rfl⟩

end Cutting.Degeneration.Transport


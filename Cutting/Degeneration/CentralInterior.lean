module

public import Cutting.Degeneration.CutOrbit
public import Cutting.Degeneration.SectionThrough
public import Cutting.Degeneration.ToricDirections
import Cutting.Degeneration.VaryingSigns

/-!
# The open orbit over the regular central balances

In the projective model the first homogeneous coordinate is the radial
image of q. Its nonvanishing is equivalent to nonvanishing of all pair
products. To approximate a prescribed representative upstairs, take a
chart section through it and lift the dense projective open orbit.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Set Hopf Cutting.Hypertoric

variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ} {c : ι → ℂ} {ℓ : ι → ℝ}

def centralInterior (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d : ℝ) :
    Set (Ambient ι κ) :=
  {p | p ∈ cutLocus L A d 0 ∧ RegularLevel (balance p) d ∧
    (∀ i, products p i ≠ 0) ∧ p.2.2.2.2 ≠ 0 ∧ (∀ j, p.2.2.2.1 j ≠ 0)}

theorem centralInterior_open (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d : ℝ) :
    ∃ U : Set (Ambient ι κ), IsOpen U ∧ centralInterior L A d = cutLocus L A d 0 ∩ U := by
  have hb := balance_continuous (ι := ι) (κ := κ)
  have hs : Continuous (fun p : Ambient ι κ => realSlack (balance p)) := by
    unfold realSlack
    fun_prop
  have hr : IsOpen {p : Ambient ι κ | RegularLevel (balance p) d} := by
    simp only [RegularLevel, ofPred_and, ofPred_forall]
    exact (isOpen_lt hs continuous_const).inter (isOpen_iInter_of_finite fun i =>
      isOpen_ne_fun ((continuous_apply i).comp hb) continuous_const)
  have hp : IsOpen {p : Ambient ι κ | ∀ i, products p i ≠ 0} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne_fun ((continuous_apply i).comp products_smooth.continuous) continuous_const
  have hu : IsOpen {p : Ambient ι κ | ∀ j, p.2.2.2.1 j ≠ 0} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_ne_fun ((continuous_apply j).comp continuous_snd.snd.snd.fst) continuous_const
  have hy : IsOpen {p : Ambient ι κ | p.2.2.2.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd.snd.snd.snd continuous_const
  exact ⟨_,hr.inter (hp.inter (hy.inter hu)),rfl⟩

variable [Nonempty ι]

theorem centralPresentation_mem_toricOpen_iff (hL : Function.Injective L)
    (h : RegularLevel ℓ d) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) (a : levelAt L ℓ d 0) :
    centralPresentation hL h haxis hc (jointMk a) ∈ toricOpen (Option κ) ↔
      (∀ i, products a.val i ≠ 0) ∧ a.val.2.2.2.2 ≠ 0 ∧ (∀ j, a.val.2.2.2.1 j ≠ 0) := by
  rw [centralPresentation,Homeomorph.trans_apply,stages_mk,centralHomeo_mk]
  refine (mk_mem_toricOpen _ _).trans ?_
  change (radialMap ℓ c (jointCoords hL a.val).1 ≠ 0 ∧ ∀ j, (jointCoords hL a.val).2 j ≠ 0) ↔ _
  have hp (i : ι) : products a.val i = c i * (jointCoords hL a.val).1 :=
    jointCoords_product hL haxis a i
  constructor
  · rintro ⟨hq,hu⟩
    have hn : (jointCoords hL a.val).1 ≠ 0 := fun he => hq (by rw [he,radialMap_zero])
    exact ⟨fun i => (hp i).trans_ne (mul_ne_zero (hc i) hn),hu none,fun j => hu (some j)⟩
  · rintro ⟨hz,hy,hu⟩
    refine ⟨fun he => ?_,?_⟩
    · have hq := (radialMap_bijective h.2 hc).injective (he.trans (radialMap_zero ℓ c).symm)
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact hz i (by rw [hp,hq,mul_zero])
    · rintro (_ | j)
      · exact hy
      · exact hu j

/-- Approximation takes place at the original balance. -/
theorem mem_closure_centralInterior_fixed (hL : Function.Injective L)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) {p : Ambient ι κ}
    (hp : p ∈ cutLocus L A d 0) (hr : RegularLevel (balance p) d) :
    p ∈ closure (centralInterior L A d ∩ {x | balance x = balance p}) := by
  let a : levelAt L (balance p) d 0 := ⟨p,hp.1⟩
  let P := centralPresentation hL hr haxis hc
  let q := P (jointMk a)
  obtain ⟨i,w,hw⟩ := chartPoint_surj q
  have hi : q ∈ chartDomain i := by
    rw [← hw]
    exact (affineChart i).map_target (mem_univ w)
  obtain ⟨f,hf,he,ha⟩ := (central_sections hL hr haxis hc).through a i hi
  let g := fun x => (f (chartCoord i x)).val
  have hg : ContinuousAt g q :=
    (hf _).continuousAt.comp ((chartCoord_continuousOn i).continuousAt
      ((isOpen_chartDomain i).mem_nhds hi))
  have hq : q ∈ closure (chartDomain i ∩ toricOpen (Option κ)) :=
    (isOpen_chartDomain i).inter_closure ⟨hi,toricOpen_dense _ q⟩
  have hgq : g q = p := congrArg Subtype.val ha
  have hs : g '' (chartDomain i ∩ toricOpen (Option κ)) ⊆
      centralInterior L A d ∩ {x | balance x = balance p} := by
    rintro _ ⟨x,⟨hx,ho⟩,rfl⟩
    let b := f (chartCoord i x)
    have hb : balance (g x) = balance p := b.property.1.2.1
    have ht : P (jointMk b) ∈ toricOpen (Option κ) := by
      rwa [show P (jointMk b) = x from (he _).trans ((affineChart i).left_inv hx)]
    refine ⟨⟨⟨?_,hb.symm ▸ hp.2⟩,hb.symm ▸ hr,
      (centralPresentation_mem_toricOpen_iff hL hr haxis hc b).mp ht⟩,hb⟩
    rw [hb]
    exact b.property
  exact hgq ▸ closure_mono hs (mem_closure_image hg hq)

theorem mem_closure_centralInterior (hL : Function.Injective L)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) {p : Ambient ι κ}
    (hp : p ∈ cutLocus L A d 0) (hr : RegularLevel (balance p) d) :
    p ∈ closure (centralInterior L A d) :=
  closure_mono inter_subset_left (mem_closure_centralInterior_fixed hL haxis hc hp hr)

end Cutting.Degeneration.Transport


module

public import Cutting.Degeneration.WallField
public import Cutting.Degeneration.WallCriterion
public import Cutting.Degeneration.CutCompact
public import Cutting.Degeneration.PositiveMoments
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Conservation and compact strips for either direction of time

First integrate the derivative of the family equations, then use the
intrinsic field on the zero set to integrate the moment equations.
The sign of the speed is immaterial.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d s t T : ℝ}
variable {p : Ambient ι κ} {hL : Function.Injective L}

private theorem stationary_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {D : Set ℝ} (hc : Convex ℝ D) (hz : 0 ∈ D)
    (hd : ∀ u ∈ D, HasDerivAt f 0 u) (ht : t ∈ D) : f t = f 0 := by
  have he := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun _ => 0) (C := 0) (fun u hu => (hd u hu).hasDerivWithinAt)
    (by simp) hz ht
  simpa [sub_eq_zero] using he

theorem wall_motion {D : Set ℝ} {q : ℝ → Ambient ι κ} {a : ℝ}
    (hc : Convex ℝ D) (hz : 0 ∈ D) (hx : q 0 ∈ cutLocus L A d s)
    (hu : MapsTo q D (wallDomain hL))
    (hd : ∀ u ∈ D, HasDerivAt q (a • wallField hL (q u)) u) (ht : t ∈ D) :
    q t ∈ cutLocus L A d (s - a*t) := by
  have hf (u : ℝ) (h : u ∈ D) : q u ∈ family L := by
    rw [← graphLift_zero hL, ← (graphLift_zero hL).mpr hx.1.1.1]
    apply stationary_on (f := (wallEq L ∘ graphLift hL) ∘ q) hc hz _ h
    intro r hr
    have H := (((wallEq_smooth L).comp (graphLift_smooth hL)).differentiable (by simp)
      (q r)).hasFDerivAt.comp_hasDerivAt r (hd r hr)
    rwa [map_smul, wallField_tangent (hu hr), smul_zero] at H
  have hm (u : ℝ) (h : u ∈ D) :
      fderiv ℝ balance (q u) (wallField hL (q u)) = 0 ∧
      fderiv ℝ amount (q u) (wallField hL (q u)) = 0 := by
    have hp := hf u h
    have hn := (hu h).1
    obtain ⟨hb,hd,_⟩ := positive_field_moments hp (positive_gradient_spec hL hp hn) hn
    rw [wallField_eq (hu h) hp]
    simpa only [map_neg, neg_eq_zero] using And.intro hb hd
  have hb : balance (q t) = balance (q 0) := by
    apply stationary_on (f := balance ∘ q) hc hz _ ht
    intro u h
    have hM := coordMoment_contDiff.differentiable (by simp)
    have hB : Differentiable ℝ (balance (ι := ι) (κ := κ)) := by unfold balance; fun_prop
    have H := (hB _).hasFDerivAt.comp_hasDerivAt u (hd u h)
    rwa [map_smul, (hm u h).1, smul_zero] at H
  refine ⟨⟨⟨hf t ht,rfl,?_⟩,?_⟩,hb.symm ▸ hx.2⟩
  · rw [← hx.1.1.2.2]
    apply stationary_on (f := amount ∘ q) hc hz _ ht
    intro u h
    have H := (amount_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u (hd u h)
    rwa [map_smul, (hm u h).2, smul_zero] at H
  · have he : (q t).1 + (a : ℂ) * t = (q 0).1 + (a : ℂ) * (0 : ℝ) := by
      apply stationary_on (f := fun u => (q u).1 + (a : ℂ) * u) hc hz _ ht
      intro u h
      have hq : HasDerivAt (fun v => (q v).1) (a • wallField hL (q u)).1 u :=
        (hasFDerivAt_id (𝕜 := ℝ) (q u)).fst.comp_hasDerivAt u (hd u h)
      have H := hq.add ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (a : ℂ))
      simp [wallField_parameter (hu h), Complex.real_smul] at H
      exact H
    simp only [hx.1.2, Complex.ofReal_zero, mul_zero, add_zero] at he
    rw [Complex.ofReal_sub, Complex.ofReal_mul]
    exact eq_sub_of_add_eq he

def wallStrip (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d T : ℝ) :
    Set (Ambient ι κ) :=
  {p | p ∈ family L ∧ amount p = d ∧ p.1 ∈ Complex.ofReal '' Icc (1-T) 1 ∧
    balance p ∈ A ∩ {ℓ | realSlack ℓ ≤ d}}

theorem wallStrip_compact (hL : Function.Injective L)
    (hA : IsCompact (A ∩ {ℓ | realSlack ℓ ≤ d})) (T : ℝ) : IsCompact (wallStrip L A d T) :=
  cutStrip_compact hL hA d (isCompact_Icc.image Complex.continuous_ofReal)

theorem mem_wallStrip (hp : p ∈ cutLocus L A d s) (hs : s ∈ Icc (1-T) 1) :
    p ∈ wallStrip L A d T :=
  ⟨hp.1.1.1, hp.1.1.2.2, ⟨s,hs,hp.1.2.symm⟩,hp.2,cut_slack hp⟩

theorem wallStrip_subset (hL : Function.Injective L)
    (hr : WallRank L (A ∩ {ℓ | realSlack ℓ ≤ d})) (hT : T < 1) :
    wallStrip L A d T ⊆ wallDomain hL := by
  intro p hp
  obtain ⟨u,hu,he⟩ := hp.2.2.1
  have hn := he.symm.trans_ne (Complex.ofReal_ne_zero.mpr
    (lt_of_lt_of_le (sub_pos.mpr hT) hu.1).ne')
  exact ⟨hn,wallD_surjective hr hp.2.2.2 hn⟩

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.GradientTrajectory
public import Cutting.Degeneration.FieldTransport
public import Cutting.Degeneration.IntervalContinuation

/-!
# Reversibility on the whole regular joint level

Use elapsed time s−r to go from parameter s to parameter r. Negative
times are allowed, so the very same equation gives the inverse map
from zero. No coordinate of U or y and no product is required to be
nonzero. The equivalence here is upstairs, before reduction.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {b : Model ι κ}

variable {d s r t : ℝ} {a a' : Ambient ι κ}

/-- One real parameter fibre before dividing by the compact group. -/
def levelAt (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (d s : ℝ) : Set (Ambient ι κ) :=
  {a | a ∈ joint L ℓ d ∧ a.1 = (s : ℂ)}

/-- The chart solution realises an integral curve of the single
ambient field. All the level equations hold throughout its interval. -/
theorem FieldTransport.trajectory (ht : FieldTransport L ℓ t a a') (hL : Function.Injective L)
    (ha : a ∈ joint L ℓ d) :
    ∃ (D : Set ℝ) (q : ℝ → Ambient ι κ), IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ t ∈ D ∧
      q 0 = a ∧ q t = a' ∧ ∀ u ∈ D, HasDerivAt q (familyField L (q u)) u ∧
        q u ∈ joint L ℓ d ∧ (q u).1 = a.1 - (u : ℂ) ∧
        coordMoment (q u).2.2.2.2 = coordMoment a.2.2.2.2 := by
  obtain ⟨D,p,ho,hc,h₀,ht,hm,hd,rfl,rfl⟩ := ht
  refine ⟨D, writeChart L ℓ ∘ p, ho,hc,h₀,ht,rfl,rfl, fun u hu => ?_⟩
  obtain ⟨ha',hy⟩ := gradient_curve_level hL hc hm hd h₀ ha hu
  exact ⟨gradient_curve_deriv hL ℓ (hm hu) (hd u hu), ha',
    gradient_curve_parameter hL ℓ hc hm hd h₀ hu, hy⟩

theorem FieldTransport.target (ht : FieldTransport L ℓ (s-r) a a') (hL : Function.Injective L)
    (ha : a ∈ levelAt L ℓ d s) : a' ∈ levelAt L ℓ d r := by
  obtain ⟨D,q,_,_,_,hu,_,he,hq⟩ := ht.trajectory hL ha.1
  obtain ⟨_,h₁,h₂,_⟩ := hq _ hu
  rw [he] at h₁ h₂
  refine ⟨h₁, ?_⟩
  rw [h₂, ha.2, Complex.ofReal_sub, sub_sub_cancel]

theorem regular_transport_exists (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ levelAt L ℓ d s) : ∃ a', FieldTransport L ℓ (s-r) a a' := by
  obtain ⟨R,hR⟩ := decoder_exists hL
  have hw := write_read hR (joint_subset_patch h ha.1)
  have hb : readChart R ℓ a ∈ chartSegment L ℓ d := by
    refine ⟨(joint_subset_patch h ha.1).2, Set.mem_preimage.mpr ?_⟩
    rw [hw]
    exact ⟨ha.1, s, hs, ha.2.symm⟩
  obtain ⟨ε,hε,hloc⟩ := compactGradientCurves hL ℓ (chartSegment_compact hL h) (fun _ hx => hx.1)
  have h₀ : (0 : ℝ) ∈ Set.Icc (s-1) s := ⟨sub_nonpos.mpr hs.2, hs.1⟩
  have ht : s-r ∈ Set.Icc (s-1) s := ⟨sub_le_sub_left hr.2 s, sub_le_self s hr.1⟩
  obtain ⟨D,p,ho,hc,hz,ht',he,hm,hd⟩ := intervalContinuation hε (convex_Icc _ _) h₀ hb hloc
    (gradientCurve_unique hL ℓ) (gradient_curve_stays hL hb (s := s) ha.2) ht
  exact ⟨_, D,p,ho,hc,hz,ht',hm,hd,he.symm ▸ hw,rfl⟩

/-- Transport to any prescribed parameter in the interval. -/
def moveLevel (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (a : levelAt L ℓ d s) : levelAt L ℓ d r :=
  let e := regular_transport_exists hL h hs hr a.property
  ⟨e.choose, e.choose_spec.target hL a.property⟩

theorem moveLevel_spec (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (a : levelAt L ℓ d s) :
    FieldTransport L ℓ (s-r) a.val (moveLevel hL h hs hr a).val :=
  (regular_transport_exists hL h hs hr a.property).choose_spec

theorem moveLevel_inverse (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Function.LeftInverse (moveLevel hL h hr hs) (moveLevel hL h hs hr) := by
  intro a
  have he := (moveLevel_spec hL h hs hr a).reverse
  rw [neg_sub] at he
  exact Subtype.ext ((moveLevel_spec hL h hr hs _).unique hL he)

/-- Time s−r is inverted by time r−s, including r = 0 or s = 0. -/
def regularTransport (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    levelAt L ℓ d s ≃ levelAt L ℓ d r where
  toFun := moveLevel hL h hs hr
  invFun := moveLevel hL h hr hs
  left_inv := moveLevel_inverse hL h hs hr
  right_inv := moveLevel_inverse hL h hr hs

theorem regularTransport_aux (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (a : levelAt L ℓ d s) :
    coordMoment (regularTransport hL h hs hr a).val.2.2.2.2 = coordMoment a.val.2.2.2.2 := by
  obtain ⟨D,q,_,_,_,ht,_,he,hq⟩ := (moveLevel_spec hL h hs hr a).trajectory hL a.property.1
  exact he ▸ (hq _ ht).2.2.2

end Cutting.Degeneration.Transport

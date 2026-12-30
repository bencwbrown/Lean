module

public import Cutting.Degeneration.SingularLimit
public import Cutting.Degeneration.BoundaryFlow

/-!
# The outer boundary as an unconditional singular example

At equality in the slack inequality there is no transverse motion.
We can construct the positive-time solution and its continuation
directly. Every solution from this level must have this form.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

open Set Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {c : ι → ℂ} {p : Ambient ι κ} {t d : ℝ}
variable {ℓ : ι → ℝ}

theorem boundary_positive (h : realSlack ℓ = d) :
    PositiveFlow L d (boundaryPath (L := L) (ℓ := ℓ) (d := d)) where
  initial a := a.property.1.2.2
  mem a t _ := (boundaryPath_mem h a t).1.1
  parameter _ _ _ := rfl
  derivative a t _ := boundaryPath_deriv h a t

theorem boundary_extension (hL : Function.Injective L)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) (h : realSlack ℓ = d) :
    ContinuousExtension L d (boundaryPath (L := L) (ℓ := ℓ) (d := d)) :=
  continuous_extension hL haxis hc (boundary_positive h)
    (boundaryPath_continuous L ℓ d).continuousOn

theorem boundary_endpoint (a : levelAt L ℓ d 1) :
    endpoint boundaryPath a = boundaryPath 0 a := by
  have he : Continuous (fun t : ℝ => boundaryPath t a) :=
    (boundaryPath_continuous L ℓ d).comp (continuous_id.prodMk continuous_const)
  exact (he.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.limUnder_eq

/-- Even without injectivity the boundary endpoint is onto its entire
central level. -/
theorem boundary_endpoint_onto (h : realSlack ℓ = d) (b : levelAt L ℓ d 0) :
    ∃ a : levelAt L ℓ d 1, endpoint boundaryPath a = b.val := by
  obtain ⟨a,ha⟩ := boundaryPath_surjective h 0 b
  exact ⟨a,(boundary_endpoint a).trans ha⟩

variable {X : Type*} {F : ℝ → X → Ambient ι κ}

theorem PositiveFlow.boundary (H : PositiveFlow L d F) (hL : Function.Injective L)
    (x : X) (a : levelAt L ℓ d 1) (ha : F 1 x = a.val) (h : realSlack ℓ = d)
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    F t x = boundaryPath t a := by
  let g := fun s => F s x - boundaryPath s a
  have hd (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : HasDerivAt g 0 s := by
    have hm := H.level hL x hs
    rw [ha, a.property.1.2.1] at hm
    have he := (H.derivative x s hs).sub (boundaryPath_deriv h a s)
    rw [boundary_field h hm.1, boundary_field h (boundaryPath_mem h a s).1, sub_self] at he
    exact he
  have he := (convex_Ioc (𝕜 := ℝ) (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun _ => 0) (C := 0) (fun s hs => (hd s hs).hasDerivWithinAt)
    (by simp) ⟨zero_lt_one,le_rfl⟩ ht
  have h1 : g 1 = 0 := sub_eq_zero.mpr (ha.trans (boundaryPath_one a).symm)
  have ht' : g t = 0 := by simpa only [h1, sub_zero, zero_mul, norm_le_zero_iff] using he
  exact sub_eq_zero.mp ht'

theorem PositiveFlow.endpoint_boundary (H : PositiveFlow L d F) (hL : Function.Injective L)
    (x : X) (a : levelAt L ℓ d 1) (ha : F 1 x = a.val) (h : realSlack ℓ = d) :
    endpoint F x = boundaryPath 0 a := by
  have he : Continuous (fun t : ℝ => boundaryPath t a) :=
    (boundaryPath_continuous L ℓ d).comp (continuous_id.prodMk continuous_const)
  apply Tendsto.limUnder_eq
  refine (he.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  exact (H.boundary hL x a ha h ht).symm

end Cutting.Degeneration.Transport

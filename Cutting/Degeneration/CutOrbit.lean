module

public import Cutting.Degeneration.JointOrbit
public import Mathlib.Analysis.Complex.Circle

/-!
# Descent over a set of residual balances

On the cut we divide by the chosen subgroup of the pair torus and the
cutting circle. This quotient retains the residual action. The endpoint
only needs to respect orbits, so the descent works on singular levels
without any freeness or injectivity hypothesis.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d s : ℝ}

def cutLocus (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d s : ℝ) :
    Set (Ambient ι κ) :=
  {p | p ∈ levelAt L (balance p) d s ∧ balance p ∈ A}

omit [Fintype ι] in
private theorem cutRotate_mul (r r' : ι → Circle) (γ δ : Circle) (p : Ambient ι κ) :
    rotateAmbient κ (fun i => (r' * r) i) (δ * γ : Circle) (δ * γ : Circle) p =
      rotateAmbient κ (fun i => r' i) δ δ (rotateAmbient κ (fun i => r i) γ γ p) :=
  jointRotate_mul (fun i => r i) (fun i => r' i) γ δ p

/-- Pair rotations are restricted to K. The cutting phase is independent. -/
def cutSetoid (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d s : ℝ)
    (K : Subgroup (ι → Circle)) : Setoid (cutLocus L A d s) where
  r x y := ∃ (r : ι → Circle) (_ : r ∈ K) (γ : Circle),
    rotateAmbient κ (fun i => r i) γ γ x.val = y.val
  iseqv := by
    constructor
    · exact fun x => ⟨1, K.one_mem, 1, jointRotate_one x.val⟩
    · rintro x y ⟨r,hr,γ,he⟩
      refine ⟨r⁻¹, K.inv_mem hr, γ⁻¹, ?_⟩
      rw [← he, ← cutRotate_mul, inv_mul_cancel, inv_mul_cancel]
      exact jointRotate_one x.val
    · rintro x y z ⟨r,hr,γ,he⟩ ⟨r',hr',δ,he'⟩
      exact ⟨r' * r, K.mul_mem hr' hr, δ * γ, by rw [cutRotate_mul, he, he']⟩

abbrev CutOrbit (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d s : ℝ)
    (K : Subgroup (ι → Circle)) := Quotient (cutSetoid L A d s K)

variable (K : Subgroup (ι → Circle))

def cutMk (x : cutLocus L A d s) : CutOrbit L A d s K := Quotient.mk _ x

theorem cutMk_eq (x y : cutLocus L A d s) :
    cutMk K x = cutMk K y ↔ ∃ (r : ι → Circle) (_ : r ∈ K) (γ : Circle),
      rotateAmbient κ (fun i => r i) γ γ x.val = y.val :=
  Quotient.eq

theorem cutMk_isQuotientMap :
    Topology.IsQuotientMap (cutMk (L := L) (A := A) (d := d) (s := s) K) :=
  isQuotientMap_quotient_mk'

theorem continuous_cutMk :
    Continuous (cutMk (L := L) (A := A) (d := d) (s := s) K) :=
  (cutMk_isQuotientMap K).continuous

theorem cutMk_surjective :
    Function.Surjective (cutMk (L := L) (A := A) (d := d) (s := s) K) :=
  (cutMk_isQuotientMap K).surjective

/-- A continuous equivariant endpoint induces a continuous map of the
cuts and surjectivity upstairs implies surjectivity on the quotient. -/
theorem descend_cut (e : cutLocus L A d 1 → cutLocus L A d 0) (he : Continuous e)
    (hr : ∀ (x y : cutLocus L A d 1) (r : ι → Circle), r ∈ K → ∀ γ : Circle,
      rotateAmbient κ (fun i => r i) γ γ x.val = y.val →
        rotateAmbient κ (fun i => r i) γ γ (e x).val = (e y).val) :
    ∃ f : CutOrbit L A d 1 K → CutOrbit L A d 0 K,
      Continuous f ∧ (∀ a, f (cutMk K a) = cutMk K (e a)) ∧
      (Function.Surjective e → Function.Surjective f) := by
  let f : CutOrbit L A d 1 K → CutOrbit L A d 0 K :=
    Quotient.lift (cutMk K ∘ e) (by
      rintro x y ⟨r,hr',γ,hxy⟩
      exact (cutMk_eq K (e x) (e y)).mpr ⟨r,hr',γ,hr x y r hr' γ hxy⟩)
  refine ⟨f, ?_, fun _ => rfl, ?_⟩
  · exact (cutMk_isQuotientMap K).continuous_iff.mpr ((continuous_cutMk K).comp he)
  · intro hs p
    obtain ⟨y,rfl⟩ := cutMk_surjective K p
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨cutMk K x, rfl⟩

end Cutting.Degeneration.Transport

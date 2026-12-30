module

public import Cutting.Degeneration.SliceReturn
public import Cutting.Degeneration.SliceCoordinates

/-!
# Smooth local models with the actual stabiliser

A slice is an embedded open coordinate domain. Its group consists
of all returns to the slice and its elements act by restrictions of
ambient linear maps. The smooth angular correction is defined locally
through every point of the slice, including points with isotropy.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E A G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CommGroup G] [TopologicalSpace G]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {R : SliceAction E A G} {Z : Set E} {p q : Z} {m : ℕ}

/-- An embedded copy of an open subset of real m-space. -/
structure SliceCoordinates (P : Set E) (m : ℕ) where
  D : Set (Fin m → ℝ)
  read : E → (Fin m → ℝ)
  lift : (Fin m → ℝ) → E
  openD : IsOpen D
  smooth : ∀ x ∈ P, ContDiffAt ℝ ∞ read x
  lift_smooth : ∀ z ∈ D, ContDiffAt ℝ ∞ lift z
  forward : MapsTo read P D
  back : MapsTo lift D P
  left : LeftInvOn lift read P
  right : RightInvOn lift read D

/-- The local uniformising space is the slice P in the original level Z. -/
structure FiniteSlice (R : SliceAction E A G) (Z : Set E) (p : Z) (m : ℕ) where
  P : Set E
  center : p.val ∈ P
  level : P ⊆ Z
  coords : SliceCoordinates P m
  finite : Finite (R.stabiliser p.val)
  invariant : ∀ g ∈ R.stabiliser p.val, MapsTo (R.act g) P P
  returns : ∀ x ∈ P, ∀ g, R.act g x ∈ P → g ∈ R.stabiliser p.val
  angle : E → A
  smooth : ∀ x ∈ P, ContDiffAt ℝ ∞ angle x
  zero : ∀ x ∈ P, angle x = 0
  correct : ∀ x ∈ P, ∀ᶠ y in 𝓝 x, y ∈ Z → R.act (R.exp (angle y)) y ∈ P

namespace FiniteSlice

def normalise (C : FiniteSlice R Z p m) (x : E) : E := R.act (R.exp (C.angle x)) x

theorem fixes (C : FiniteSlice R Z p m) {x : E} (h : x ∈ C.P) :
    C.normalise x = x := by rw [normalise,C.zero x h,R.exp_zero,R.one]

theorem normalise_smooth (C : FiniteSlice R Z p m) {x : E} (h : x ∈ C.P) :
    ContDiffAt ℝ ∞ C.normalise x :=
  R.smooth.contDiffAt.comp x ((C.smooth x h).prodMk contDiffAt_id)

end FiniteSlice

/-- Restrict a submersion chart to any smaller open neighbourhood,
and express its model space in the requested real dimension. -/
theorem slice_domain [FiniteDimensional ℝ E]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : E → H) (a : E) (hs : ContDiff ℝ ∞ F)
    (ho : Function.Surjective (fderiv ℝ F a))
    (hd : Module.finrank ℝ (fderiv ℝ F a).ker = m) :
    ∃ V : Set E, IsOpen V ∧ a ∈ V ∧
      ∀ U : Set E, IsOpen U → U ⊆ V →
        Nonempty (SliceCoordinates (U ∩ {x | F x = F a}) m) := by
  let T := (fderiv ℝ F a).ker
  let e : T ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (hd.trans (Module.finrank_fin_fun ℝ).symm)
  obtain ⟨V,D,f,k,hV,ha,hD,hf,hk,h₁,h₂,h₃,h₄⟩ := slice_coordinates F a hs ho
  refine ⟨V,hV,ha,?_⟩
  intro U hu hsub
  let D' := D ∩ k ⁻¹' U
  have hD' : IsOpen D' := hk.continuousOn.isOpen_inter_preimage hD hu
  refine ⟨⟨e.symm ⁻¹' D',e ∘ f,k ∘ e.symm,hD'.preimage e.symm.continuous,
    fun x hx => e.contDiff.contDiffAt.comp _ (hf.contDiffAt (hV.mem_nhds (hsub hx.1))),
    fun z hz => (hk.contDiffAt (hD.mem_nhds hz.1)).comp _ e.symm.contDiff.contDiffAt,
    ?_,?_,?_,?_⟩⟩
  · intro x hx
    have h : x ∈ V ∩ {x | F x = F a} := ⟨hsub hx.1,hx.2⟩
    change e.symm (e (f x)) ∈ D'
    rw [e.symm_apply_apply]
    exact ⟨h₁ h,show k (f x) ∈ U from (h₃ h).symm ▸ hx.1⟩
  · exact fun _ hz => ⟨hz.2,(h₂ hz.1).2⟩
  · intro x hx
    simp only [Function.comp_apply,e.symm_apply_apply]
    exact h₃ ⟨hsub hx.1,hx.2⟩
  intro z hz
  change e (f (k (e.symm z))) = z
  rw [h₄ hz.1,e.apply_symm_apply]

end Cutting.Degeneration.Transport

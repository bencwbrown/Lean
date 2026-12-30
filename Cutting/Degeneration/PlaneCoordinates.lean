module

public import Cutting.Degeneration.TensorDegree
public import Cutting.Degeneration.RayGrading
public import Cutting.Degeneration.FiniteRay
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The eighteen coordinates for the cut of the cotangent bundle of the projective plane

A raw monomial of degree one can contain a matched pair. Its class lies
in the span of the eighteen degree-one normal forms. Thus, if the degree-one
raw labels generate the exponent monoid, these same eighteen forms generate
the whole graded algebra over the coefficient ring.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.ProjectivePlane

/-- Fix one numbering of the first slice, independent of all coefficients. -/
def planeIndex : Slice 1 1 1 ≃ Fin 18 :=
  (Nat.equivFinOfCardPos (α := Slice 1 1 1) (by rw [card_first_slice]; decide)).trans
    (finCongr card_first_slice)

variable {R : Type} [CommRing R] (F : Fin 3 → Coeff R 2)
  (hF : ∀ i, (F i).IsHomogeneous 1)

/-- The normal form attached to the i-th degree-one lattice point. -/
def planeCoordinate (i : Fin 18) : ray F normals (lift 1) 1 hF :=
  ⟨term F normals (lift 1) 1 (includeDegree normals (lift 1) 1 1 (planeIndex.symm i)),
    term_mem F normals (lift 1) 1 _⟩

theorem planeCoordinate_degree (i : Fin 18) :
    planeCoordinate F hF i ∈ rayGrade F normals (lift 1) 1 hF 1 := by
  have h : (planeCoordinate F hF i).val ∈ tensorDegree F normals (lift 1) 1 1 := by
    rw [tensorDegree_eq F normals (lift 1) 1 1 hF]
    exact Submodule.subset_span ⟨planeIndex.symm i, rfl⟩
  exact h.2

theorem planeCoordinate_adjoin (hc : AddSubmonoid.closure
    {a : RawLabel (Fin 3) 2 | a ∈ rawCone normals (lift 1) 1 2 ∧ a.1 = 1} =
      rawCone normals (lift 1) 1 2) :
    Algebra.adjoin R (Set.range (planeCoordinate F hF)) = ⊤ := by
  let D := ray F normals (lift 1) 1 hF
  let S := Algebra.adjoin R (Set.range (planeCoordinate F hF))
  have hs : tensorDegree F normals (lift 1) 1 1 ≤ (S.map D.val).toSubmodule := by
    rw [tensorDegree_eq F normals (lift 1) 1 1 hF]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    refine ⟨planeCoordinate F hF (planeIndex a), Algebra.subset_adjoin (Set.mem_range_self _), ?_⟩
    change term F normals (lift 1) 1 (includeDegree normals (lift 1) 1 1
      (planeIndex.symm (planeIndex a))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hd : D ≤ S.map D.val := by
    refine (adjoin_rawTag F normals (lift 1) 1 hF hc).ge.trans (Algebra.adjoin_le ?_)
    rintro _ ⟨a, ⟨ha, hm⟩, rfl⟩
    apply hs
    refine ⟨rawTag_mem F normals (lift 1) 1 ha hF, raw F a.2.1 a.2.2, ?_⟩
    rw [rawTag, hm]
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := Subalgebra.mem_map.mp (hd x.property)
  exact (show y = x from Subtype.ext he) ▸ hy

theorem plane_coordinates (hc : AddSubmonoid.closure
    {a : RawLabel (Fin 3) 2 | a ∈ rawCone normals (lift 1) 1 2 ∧ a.1 = 1} =
      rawCone normals (lift 1) 1 2) :
    ∃ x : Fin 18 → ↥(ray F normals (lift 1) 1 hF),
      (∀ i, x i ∈ rayGrade F normals (lift 1) 1 hF 1) ∧ Algebra.adjoin R (Set.range x) = ⊤ :=
  ⟨planeCoordinate F hF, planeCoordinate_degree F hF, planeCoordinate_adjoin F hF hc⟩

end Cutting.Degeneration.ProjectivePlane

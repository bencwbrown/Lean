module

public import Cutting.Degeneration.Theorem21Family
public import Cutting.Degeneration.PlaneEmbedding
import Mathlib.Data.Finset.Card

/-!
# The punctured family in the eighteen coordinates of Example 2.2

For the cut of the cotangent bundle of the projective plane at a = d = 1,
the three words zᵢ s₂ acquire a factor of τ. The remaining fifteen
coordinates are fixed. The same numbering is used by embedding17.
-/

@[expose] public noncomputable section

open scoped TensorProduct
namespace Cutting.Degeneration.ProjectivePlane

/-- The three labels with β a coordinate vector, h = 0 and k₂ = 1. -/
def transverseLabel (j : Fin 3) : Slice 1 1 1 :=
  ⟨(![(1, 0), (0, 1), (0, 0)] j, ![0, 1]), by
    rw [natLabel_mem_labelCone, weight_eq, slack_forms, Fin.sum_univ_two]
    fin_cases j <;> simp⟩

/-- Indices in the numbering of the projective embedding. -/
def transverseIndices : Finset (Fin 18) :=
  {planeIndex (transverseLabel 0), planeIndex (transverseLabel 1), planeIndex (transverseLabel 2)}

theorem transverseIndices_card : transverseIndices.card = 3 := by
  have hx (i j : Fin 3) : planeIndex (transverseLabel i) = planeIndex (transverseLabel j) ↔
      i = j := by
    rw [planeIndex.injective.eq_iff]
    fin_cases i <;> fin_cases j <;> simp [transverseLabel, Subtype.ext_iff]
  simp [transverseIndices, Finset.card_insert_of_notMem, hx]

theorem plane_transverseDegree (i : Fin 18) :
    transverseDegree normals (lift 1) 1
      (includeDegree normals (lift 1) 1 1 (planeIndex.symm i)) =
      if i ∈ transverseIndices then 1 else 0 := by
  obtain ⟨p, rfl⟩ := planeIndex.surjective i
  have hp := p.property
  rw [natLabel_mem_labelCone, weight_eq, slack_forms, Fin.sum_univ_two] at hp
  have hm : planeIndex p ∈ transverseIndices ↔ p.val.2 1 = 1 := by
    simp only [transverseIndices, Finset.mem_insert, Finset.mem_singleton,
      planeIndex.injective.eq_iff]
    constructor
    · rintro (rfl | rfl | rfl) <;> rfl
    · intro h
      have hk : p.val.2 = ![0,1] := by
        funext j
        fin_cases j <;> simp <;> omega
      have hx : p.val.1 = (1, 0) ∨ p.val.1 = (0, 1) ∨ p.val.1 = (0, 0) := by
        simp only [Prod.ext_iff]
        omega
      rcases hx with h₁ | h₂ | h₃
      · exact Or.inl (Subtype.ext (Prod.ext h₁ hk))
      · exact Or.inr (Or.inl (Subtype.ext (Prod.ext h₂ hk)))
      · exact Or.inr (Or.inr (Subtype.ext (Prod.ext h₃ hk)))
  rw [Equiv.symm_apply_apply, if_congr hm rfl rfl]
  simp [transverseDegree, includeDegree, natLabel]
  split <;> omega

variable {K : Type} [Field K] (A : Fin 3 → Fin 1 → K)

/-- Pullback of the eighteen homogeneous coordinates through the transverse substitution. -/
theorem planeCoordinate_product (i : Fin 18) :
    (unitBaseChange (puncturedRing K) A normals (lift 1) 1 normals_injective
      (puncturedUnit K)).symm (1 ⊗ₜ[K] planeCoordinate (axis A 1) (axis_linear _ _) i) =
    (if i ∈ transverseIndices then algebraMap (Polynomial K) (puncturedRing K) Polynomial.X
      else 1) • (1 ⊗ₜ[Polynomial K] planeCoordinate (family A) (axis_linear _ _) i) := by
  erw [planeCoordinate_basis, planeCoordinate_basis]
  erw [unitBaseChange_symm_basis, plane_transverseDegree]
  split <;> simp

end Cutting.Degeneration.ProjectivePlane

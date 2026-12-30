module

public import Cutting.Degeneration.ProjectiveFamily
public import Cutting.Degeneration.PlaneRawGeneration
public import Cutting.Degeneration.PlaneCoordinates

/-!
# An embedding into projective 17-space for Example 2.2

At a = d = 1 the first degree already suffices. Its eighteen normal
forms are defined over the polynomial base. A single numbering works
for the entire family and survives evaluation at every parameter.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Keep the map and its defining properties together when applying the
degree-one presentation to a graded subalgebra. -/
def subCoordinateEmbedding {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (D : Subalgebra R T) (𝒜 : ℕ → Submodule R D) [GradedAlgebra 𝒜] (n : ℕ)
    (x : Fin (n+1) → D) (hx : ∀ i, x i ∈ 𝒜 1) (ht : Algebra.adjoin R (Set.range x) = ⊤) :
    {j : subProjScheme D 𝒜 ⟶ projectiveSpace R n //
      IsClosedImmersion j ∧ j ≫ projectiveSpaceToBase R n = subProj D 𝒜} :=
  let F := linearPresentation (R := R) (B := ↥D) 𝒜 x hx ht
  ⟨F.immersion, F.immersion_closed, F.immersion_over⟩

namespace ProjectivePlane

theorem planeCoordinate_basis {R : Type} [CommRing R] (F : Fin 3 → Coeff R 2)
    (hF : ∀ i, (F i).IsHomogeneous 1) (i : Fin 18) :
    planeCoordinate F hF i =
      rayBasis F normals (lift 1) 1 hF normals_injective
        (includeDegree normals (lift 1) 1 1 (planeIndex.symm i)) := by
  apply Subtype.ext
  rw [rayBasis_apply]
  rfl

variable {K : Type} [Field K] (A : Fin 3 → Fin 1 → K)

/-- The i-th coordinate specialises to the i-th coordinate, also at zero. -/
theorem planeCoordinate_specializes (t : K) (i : Fin 18) :
    rayEval A t normals (lift 1) 1 (planeCoordinate (family A) (axis_linear _ _) i) =
      planeCoordinate (axis A t) (axis_linear A t) i := by
  have h := congrArg (rayEval A t normals (lift 1) 1)
    (planeCoordinate_basis (family A) (axis_linear _ _) i)
  exact h.trans ((rayEval_basis A t normals (lift 1) 1 normals_injective
    (includeDegree normals (lift 1) 1 1 (planeIndex.symm i))).trans
    (planeCoordinate_basis (axis A t) (axis_linear A t) i).symm)

set_option maxHeartbeats 400000 in
/-- Present the family and each of its specialisations by the same coordinates. -/
def embedding17For {R : Type} [CommRing R] (F : Fin 3 → Coeff R 2)
    (hF : ∀ i, (F i).IsHomogeneous 1) :=
  @subCoordinateEmbedding R (Tagged F) _ _ _
    (ray F normals (lift 1) 1 hF) (rayGrade F normals (lift 1) 1 hF)
    (rayGradedAlgebra F normals (lift 1) 1 hF) 17
    (planeCoordinate F hF)
    (planeCoordinate_degree F hF)
    (planeCoordinate_adjoin F hF rawCone_generated_in_one)

set_option maxHeartbeats 500000 in
/-- The relative closed immersion given by the eighteen normal forms. -/
def embedding17 :
    {j : familyScheme A normals (lift 1) 1 ⟶ projectiveSpace (Polynomial K) 17 //
      IsClosedImmersion j ∧
        j ≫ projectiveSpaceToBase (Polynomial K) 17 = projFamily A normals (lift 1) 1} :=
  embedding17For (family A) (axis_linear _ _)

end ProjectivePlane
end Cutting.Degeneration

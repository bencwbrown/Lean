module

public import Cutting.Degeneration.Theorem21Toric
public import Cutting.Degeneration.PlaneEmbedding

/-!
# Character weights on the specialised basis

A label records the tensor degree separately. Removing that degree gives
its torus character and remains injective on a fixed degree. This explains
how the extra torus coordinates separate the copies of a residual weight.
-/

@[expose] public noncomputable section

open AddMonoidAlgebra
namespace Cutting.Degeneration

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [Field K] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

theorem centralCoaction_basis (hL : Function.Injective L) (p : labelCone L lam d (r+1)) :
    coneCoaction L lam d (r+1) K (centralEval A L lam d hL
      (rayBasis (family A) L lam d (axis_linear _ _) hL p)) =
        single p (single p.val.2 1) := by
  have e : centralEval A L lam d hL
      (rayBasis (family A) L lam d (axis_linear _ _) hL p) = single p 1 := by
    rw [centralEval_apply]
    erw [rayEval_basis]
    apply (centralEquiv L lam d A hL).injective
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [rayBasis_apply, centralEquiv_single]
  rw [e, coneCoaction_single]

/-- Distinct labels in a common tensor degree have distinct torus weights. -/
def degreeCharacter (m n : ℕ) (a : DegreeIndex L lam d m n) : torusLattice M n :=
  (includeDegree L lam d m a).val.2

omit [Fintype ι] in
theorem degreeCharacter_injective (m n : ℕ) : Function.Injective (degreeCharacter L lam d m n) := by
  intro a b h
  apply includeDegree_injective L lam d m
  exact Subtype.ext (Prod.ext rfl h)

namespace ProjectivePlane

/-- The weights use exactly the numbering chosen in the relative embedding. -/
def planeCharacter (i : Fin 18) : torusLattice (ℤ × ℤ) 2 :=
  degreeCharacter normals (lift 1) 1 1 2 (planeIndex.symm i)

theorem planeCharacter_injective : Function.Injective planeCharacter :=
  (degreeCharacter_injective normals (lift 1) 1 1 2).comp planeIndex.symm.injective

theorem planeCoordinate_coaction (A : Fin 3 → Fin 1 → K) (i : Fin 18) :
    coneCoaction normals (lift 1) 1 2 K
      (centralEval A normals (lift 1) 1 normals_injective
        (planeCoordinate (family A) (axis_linear _ _) i)) =
    single (includeDegree normals (lift 1) 1 1 (planeIndex.symm i))
      (single (planeCharacter i) 1) := by
  erw [planeCoordinate_basis]
  exact centralCoaction_basis A normals (lift 1) 1 normals_injective _

end ProjectivePlane
end Cutting.Degeneration

module

public import Cutting.Degeneration.UnitBaseChange

/-!
# Coordinates of the product isomorphism

Pulling a section of the constant family back to the varying family
multiplies it by the parameter raised to its total transverse exponent.
In particular neither its residual label nor its auxiliary exponent changes.
-/

@[expose] public noncomputable section

open scoped TensorProduct
namespace Cutting.Degeneration

variable {ι M R : Type} [Fintype ι] [AddCommGroup M] [CommRing R] {r : ℕ}
  (A : ι → Fin r → R) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)
  (hL : Function.Injective L)

/-- The retained slot zero records y. Only the subsequent slots count here. -/
def transverseDegree (a : labelCone L lam d (r+1)) : ℕ :=
  ∑ j : Fin r, (a.val.2.2 j.succ).toNat

theorem puncturedRayEquiv_basis (u : Rˣ) (a : labelCone L lam d (r+1)) :
    puncturedRayEquiv A u L lam d (rayBasis (axis A 1) L lam d (axis_linear A 1) hL a) =
      (u : R) ^ transverseDegree L lam d a •
        rayBasis (axis A (u : R)) L lam d (axis_linear A _) hL a := by
  apply Subtype.ext
  rw [puncturedRayEquiv_apply, Subalgebra.coe_smul, rayBasis_apply, rayBasis_apply]
  simp only [term, entry, puncturedTaggedEquiv_single, puncturedEquiv_word, complete_succ,
    AddMonoidAlgebra.smul_single, transverseDegree]

variable (S : Type) [CommRing S] [Algebra R S] [Algebra (Polynomial R) S]
  [IsScalarTower R (Polynomial R) S]

/-- In the contravariant direction, sections on the fibre at one pull
back to the same labelled sections with a Laurent monomial coefficient. -/
theorem unitBaseChange_symm_basis (hu : IsUnit (algebraMap (Polynomial R) S Polynomial.X))
    (a : labelCone L lam d (r+1)) :
    (unitBaseChange S A L lam d hL hu).symm
        (1 ⊗ₜ[R] rayBasis (axis A 1) L lam d (axis_linear A 1) hL a) =
      (algebraMap (Polynomial R) S Polynomial.X) ^ transverseDegree L lam d a •
        (1 ⊗ₜ[Polynomial R] rayBasis (family A) L lam d (axis_linear _ _) hL a) := by
  let B := fun i j => algebraMap R S (A i j)
  let f := rayBaseChange (F := family A) (G := axis B (hu.unit : S))
    (by intro i; rw [map_family_algebraMap, hu.unit_spec])
    L lam d (axis_linear _ _) (axis_linear B _) hL
  let g := rayBaseChange (F := axis A 1) (G := axis B 1)
    (by intro i; rw [map_axis, map_one])
    L lam d (axis_linear A 1) (axis_linear B 1) hL
  change f.symm (puncturedRayEquiv B hu.unit L lam d (g _)) = _
  apply f.injective
  rw [AlgEquiv.apply_symm_apply, map_smul]
  unfold f g
  erw [rayBaseChange_basis, rayBaseChange_basis, puncturedRayEquiv_basis]
  rfl

end Cutting.Degeneration

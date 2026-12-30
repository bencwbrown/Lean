module

public import Cutting.Degeneration.RayBaseChange
public import Cutting.Degeneration.Punctured

/-!
# The product family over the punctured parameter line

Let S be any algebra over R[τ] in which τ becomes a unit. After extending
coefficients to S, the family has parameter equal to the image of τ. The
transverse rescaling over S then identifies it with the constant family
pulled back from the fibre at one.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open scoped TensorProduct
open MvPolynomial

variable {ι M R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]
  [Algebra (Polynomial R) S] [IsScalarTower R (Polynomial R) S]
  {r : ℕ} (A : ι → Fin r → R)

/-- Both coefficient maps agree on the constants of the polynomial ring. -/
theorem map_family_algebraMap (i : ι) :
    map (algebraMap (Polynomial R) S) (family A i) =
      axis (fun i j => algebraMap R S (A i j)) (algebraMap (Polynomial R) S Polynomial.X) i := by
  have hC : ∀ a : R, algebraMap (Polynomial R) S (Polynomial.C a) = algebraMap R S a :=
    fun a => (IsScalarTower.algebraMap_apply R (Polynomial R) S a).symm
  simp only [family, map_axis, hC]

variable [Fintype ι] [AddCommGroup M] (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)
  (hL : Function.Injective L)

/-- The family is a product over every base on which the parameter is a unit,
in particular over the coordinate ring of the punctured line. -/
def unitBaseChange (hu : IsUnit (algebraMap (Polynomial R) S Polynomial.X)) :
    S ⊗[Polynomial R] ↥(ray (family A) L lam d (axis_linear _ _)) ≃ₐ[S]
      S ⊗[R] ↥(ray (axis A 1) L lam d (axis_linear A 1)) := by
  let B := fun i j => algebraMap R S (A i j)
  let f := rayBaseChange (F := family A) (G := axis B (hu.unit : S))
    (by intro i; rw [map_family_algebraMap, hu.unit_spec])
    L lam d (axis_linear _ _) (axis_linear B _) hL
  let g := rayBaseChange (F := axis A 1) (G := axis B 1)
    (by intro i; rw [map_axis, map_one])
    L lam d (axis_linear A 1) (axis_linear B 1) hL
  exact f.trans ((puncturedRayEquiv B hu.unit L lam d).symm.trans g.symm)

end Cutting.Degeneration

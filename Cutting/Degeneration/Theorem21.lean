module

public import Cutting.Degeneration.Central
public import Cutting.Degeneration.Degrees
public import Cutting.Degeneration.FiniteCone
public import Cutting.Degeneration.FiniteRay
public import Cutting.Degeneration.Normalization
public import Cutting.Degeneration.ProjectivePlane
public import Cutting.Degeneration.Punctured
public import Cutting.Degeneration.RayBaseChange

/-!
# The algebra of the axial degeneration (Theorem 2.1)

We work in split coordinates with the axial coefficients normalised to one.
There are r transverse variables and n = r + 1 moment variables. Tensoring
the family at zero gives the full semigroup algebra, with no choice of
scalars on its monomials. Evaluation at any unit gives the algebra at one.
The projective and symplectic statements are separate geometric steps.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric
open scoped TensorProduct

variable {ι M R : Type} [Fintype ι] [AddCommGroup M] [CommRing R] {r : ℕ}
  (A : ι → Fin r → R) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

/-- The subalgebra of the tagged pair quotient defined by the prescribed weights. -/
abbrev totalRay := ray (family A) L lam d (axis_linear _ _)

/-- The actual tensor fibre at zero, identified with the cone algebra. -/
def centralFibreEquiv (hL : Function.Injective L) :
    letI := (Polynomial.evalRingHom (0 : R)).toAlgebra
    R ⊗[Polynomial R] ↥(totalRay A L lam d) ≃ₐ[R]
      AddMonoidAlgebra R (labelCone L lam d (r+1)) :=
  letI := (Polynomial.evalRingHom (0 : R)).toAlgebra
  (raySpecializationEquiv A 0 L lam d hL).trans (centralEquiv L lam d A hL).symm

/-- Specialisation sends the basis vector with label k to the monomial with label k. -/
theorem centralFibreEquiv_basis (hL : Function.Injective L)
    (k : labelCone L lam d (r+1)) :
    letI := (Polynomial.evalRingHom (0 : R)).toAlgebra
    centralFibreEquiv A L lam d hL
      (1 ⊗ₜ[Polynomial R] rayBasis (family A) L lam d (axis_linear _ _) hL k) =
        AddMonoidAlgebra.single k 1 := by
  let _ := (Polynomial.evalRingHom (0 : R)).toAlgebra
  rw [centralFibreEquiv, AlgEquiv.trans_apply, raySpecializationEquiv_basis]
  apply (centralEquiv L lam d A hL).injective
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [rayBasis_apply, centralEquiv_single]

/-- The tensor fibre at a unit is isomorphic to the ray algebra at one. -/
def unitFibreEquiv (hL : Function.Injective L) (u : Rˣ) :
    letI := (Polynomial.evalRingHom (u : R)).toAlgebra
    R ⊗[Polynomial R] ↥(totalRay A L lam d) ≃ₐ[R]
      ↥(ray (axis A 1) L lam d (axis_linear A 1)) :=
  letI := (Polynomial.evalRingHom (u : R)).toAlgebra
  (raySpecializationEquiv A (u : R) L lam d hL).trans (puncturedRayEquiv A u L lam d).symm

/-- Finite generation, freeness, flatness, saturation and ranks in Theorem 2.1.
The two fibre isomorphisms above retain the maps themselves. -/
theorem theorem21_algebra [Nontrivial R] (hL : Function.Injective L) :
    Algebra.FiniteType (Polynomial R) ↥(totalRay A L lam d) ∧
    Module.Free (Polynomial R) ↥(totalRay A L lam d) ∧
    Module.Flat (Polynomial R) ↥(totalRay A L lam d) ∧
    (labelCone L lam d (r+1)).FG ∧
    (∀ (a : Label M (r+1)) (k : ℕ), 0 < k →
      k • a ∈ labelCone L lam d (r+1) → a ∈ labelCone L lam d (r+1)) ∧
    (∀ (t : R) (m : ℕ) (x : M),
      let β := labelWeight L lam m x
      Module.finrank R (piece (axis A t) β (m*d)) =
        if slack β ≤ m*d then (m*d - slack β + (r+1)).choose (r+1) else 0) ∧
    (∀ (t : R) (m : ℕ) (x : M) (h : ℕ),
      let β := labelWeight L lam m x
      Module.finrank R (auxPiece (axis A t) β (m*d) h) =
        if slack β + h ≤ m*d then (m*d - slack β - h + r).choose r else 0) :=
  ⟨ray_finiteType (family A) L lam d (axis_linear _ _),
   Module.Free.of_basis (rayBasis (family A) L lam d (axis_linear _ _) hL),
   ray_flat (family A) L lam d (axis_linear _ _) hL,
   labelCone_fg L lam d (r+1) hL,
   fun a _ hk => labelCone_saturated L lam d a hk,
   fun t m x => piece_rank (axis A t) (axis_linear A t) (labelWeight L lam m x) (m*d),
   fun t m x h => auxPiece_rank (axis A t) (labelWeight L lam m x) (m*d) h⟩

end Cutting.Degeneration

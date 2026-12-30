module

public import Cutting.Degeneration.ConeGrading
public import Cutting.Degeneration.TorusCoordinates
public import Mathlib.RingTheory.GradedAlgebra.AlgHom

/-!
# The diagonal action on the cone algebra

A point of the torus evaluates each lattice character at a unit of the
coefficient ring. Multiplying the coefficient of each monomial by this
unit respects products. The tensor degree does not enter the evaluation,
so these automorphisms preserve the grading and commute with passage to
the character algebra.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open AddMonoidAlgebra

section Diagonal

variable {K A : Type} [CommRing K] [AddCommMonoid A] (χ : A →+ Additive Kˣ)

/-- The character evaluated on a monomial gives its scalar multiplier. -/
def weightedMonomial : Multiplicative A →* AddMonoidAlgebra K A where
  toFun a := single a.toAdd ((χ a.toAdd).toMul : K)
  map_one' := by
    rw [toAdd_one, map_zero, toMul_zero, Units.val_one]
    rfl
  map_mul' a b := by
    rw [toAdd_mul, map_add, toMul_add, Units.val_mul,
      single_mul_single]

/-- Diagonal action with multiplier χ on a monoid algebra. -/
def diagonalAction : AddMonoidAlgebra K A →ₐ[K] AddMonoidAlgebra K A :=
  AddMonoidAlgebra.lift K _ A (weightedMonomial χ)

theorem diagonalAction_single (a : A) (c : K) :
    diagonalAction χ (single a c) = single a (c * ((χ a).toMul : K)) := by
  rw [diagonalAction, AddMonoidAlgebra.lift_single]
  change c • single a ((χ a).toMul : K) = _
  rw [smul_single, smul_eq_mul]

theorem diagonalAction_coeff (x : AddMonoidAlgebra K A) (a : A) :
    (diagonalAction χ x).coeff a = x.coeff a * ((χ a).toMul : K) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy =>
    rw [map_add, coeff_add, coeff_add, add_apply, add_apply, hx, hy, add_mul]
  | single b r =>
    rw [diagonalAction_single, coeff_single, coeff_single]
    by_cases h : a = b
    · subst b
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h, zero_mul]

end Diagonal

variable {ι M : Type} [AddCommGroup M] (K : Type) [CommRing K]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℤ) (n : ℕ)
  (χ ψ : (M × (Fin n → ℤ)) →+ Additive Kˣ)

/-- The unit multipliers depend only on the residual and retained coordinates. -/
def coneAction : coneGrade L lam d n K →ₐᵍ[K] coneGrade L lam d n K where
  toAlgHom := diagonalAction (χ.comp (torusExponent L lam d n))
  map_mem := by
    intro m x hx
    rw [mem_coneGrade] at hx ⊢
    intro a ha
    apply hx
    intro h
    apply ha
    change (diagonalAction (χ.comp (torusExponent L lam d n)) x).coeff a = _
    rw [diagonalAction_coeff, h, zero_mul]

theorem coneAction_single (a : labelCone L lam d n) (c : K) :
    coneAction K L lam d n χ (single a c) = single a (c * ((χ a.val.2).toMul : K)) :=
  diagonalAction_single (χ.comp (torusExponent L lam d n)) a c

theorem coneAction_coeff (x : AddMonoidAlgebra K (labelCone L lam d n))
    (a : labelCone L lam d n) :
    (coneAction K L lam d n χ x).coeff a = x.coeff a * ((χ a.val.2).toMul : K) :=
  diagonalAction_coeff (χ.comp (torusExponent L lam d n)) x a

theorem coneAction_zero :
    coneAction K L lam d n 0 = GradedAlgHom.id K (coneGrade L lam d n K) := by
  apply GradedAlgHom.ext
  intro x
  apply AddMonoidAlgebra.coeff_injective
  ext a
  rw [coneAction_coeff]
  change x.coeff a * 1 = x.coeff a
  exact mul_one _

theorem coneAction_add :
    coneAction K L lam d n (χ + ψ) =
      (coneAction K L lam d n χ).comp (coneAction K L lam d n ψ) := by
  apply GradedAlgHom.ext
  intro x
  apply AddMonoidAlgebra.coeff_injective
  ext a
  rw [GradedAlgHom.comp_apply, coneAction_coeff, coneAction_coeff, coneAction_coeff,
    AddMonoidHom.add_apply, toMul_add, Units.val_mul, mul_assoc, mul_comm
      ((χ a.val.2).toMul : K)]

/-- Inverting the point of the torus gives the inverse graded map. -/
def coneActionEquiv : AddMonoidAlgebra K (labelCone L lam d n) ≃ₐ[K]
    AddMonoidAlgebra K (labelCone L lam d n) :=
  AlgEquiv.ofAlgHom (coneAction K L lam d n χ).toAlgHom (coneAction K L lam d n (-χ)).toAlgHom
    (by
      have hi : χ + -χ = 0 := AddMonoidHom.ext fun z => add_neg_cancel (χ z)
      rw [← GradedAlgHom.comp_toAlgHom, ← coneAction_add, hi, coneAction_zero,
        GradedAlgHom.id_toAlgHom])
    (by
      have hi : -χ + χ = 0 := AddMonoidHom.ext fun z => neg_add_cancel (χ z)
      rw [← GradedAlgHom.comp_toAlgHom, ← coneAction_add, hi, coneAction_zero,
        GradedAlgHom.id_toAlgHom])

theorem coneActionEquiv_apply (x : AddMonoidAlgebra K (labelCone L lam d n)) :
    coneActionEquiv K L lam d n χ x = coneAction K L lam d n χ x := rfl

/-- On forgetting the degree, the same point acts by translation on characters. -/
theorem torusMap_coneAction (x : AddMonoidAlgebra K (labelCone L lam d n)) :
    torusMap L lam d n K (coneAction K L lam d n χ x) =
      diagonalAction χ (torusMap L lam d n K x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single a c => rw [coneAction_single, torusMap_single, torusMap_single, diagonalAction_single]

end Cutting.Degeneration

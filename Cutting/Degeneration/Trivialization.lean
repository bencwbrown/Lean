module

public import Cutting.Degeneration.Pieces

/-!
# The punctured trivialisation on the weight pieces

Theorem 2.1. A nonzero parameter over a field, or a unit over any
coefficient ring, acts on the standard monomial basis by a diagonal
matrix. Only transverse exponents enter the diagonal. Consequently
the quotient isomorphism itself identifies the graded pieces.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric MvPolynomial

variable {ι R : Type} [CommRing R] {r : ℕ}

/-- Neither the axial exponent in slot zero nor the auxiliary exponent in
slot one contributes a power of the parameter. -/
theorem stretch_monomial (u : R) (k : Slots r → ℕ) :
    stretch u r (monomial (exps k) (1 : R)) =
      (u ^ (∑ j : Fin r, k j.succ.succ)) • monomial (exps k) (1 : R) := by
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [map_mul, map_pow, map_prod, stretch_X, exps_apply, Fin.val_succ,
    Fin.val_zero, Nat.zero_lt_succ, ite_true,
    show ∀ j : Fin r, ¬ j.val + 1 + 1 < 2 from fun _ => by omega,
    show 1 < 2 from by decide, ite_false, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, smul_eq_C_mul, map_pow]
  ring

variable (A : ι → Fin r → R) (u : Rˣ)

/-- The punctured isomorphism on coefficient polynomials. -/
theorem puncturedEquiv_coeff (a : Coeff R (r + 1)) :
    puncturedEquiv A u (algebraMap (Coeff R (r + 1)) (PairRing (axis A 1)) a) =
      algebraMap (Coeff R (r + 1)) (PairRing (axis A (u : R))) (stretch (u : R) r a) := by
  change Ideal.Quotient.mk (relations (axis A (u : R)))
      (map (stretch (u : R) r).toRingHom (C a)) =
    Ideal.Quotient.mk (relations (axis A (u : R))) (C (stretch (u : R) r a))
  rw [map_C]
  rfl

/-- Constant coefficients are fixed, so the same map is an R-algebra isomorphism. -/
def puncturedAlgEquiv :
    PairRing (axis A 1) ≃ₐ[R] PairRing (axis A (u : R)) :=
  AlgEquiv.ofCommutes (puncturedEquiv A u) (by
    intro a
    rw [IsScalarTower.algebraMap_apply R (Coeff R (r + 1)) (PairRing (axis A 1)),
      IsScalarTower.algebraMap_apply R (Coeff R (r + 1)) (PairRing (axis A (u : R))),
      puncturedEquiv_coeff, MvPolynomial.algebraMap_eq, stretch_C])

@[simp] theorem puncturedAlgEquiv_apply (x : PairRing (axis A 1)) :
    puncturedAlgEquiv A u x = puncturedEquiv A u x := rfl

/-- The action on the quotient is semilinear for the substitution on its
larger polynomial coefficient ring. -/
theorem puncturedEquiv_smul (a : Coeff R (r + 1)) (x : PairRing (axis A 1)) :
    puncturedEquiv A u (a • x) = stretch (u : R) r a • puncturedEquiv A u x := by
  calc
    _ = puncturedEquiv A u (algebraMap (Coeff R (r + 1)) _ a * x) :=
      congrArg (puncturedEquiv A u) (Algebra.smul_def a x)
    _ = _ := by
      rw [map_mul, puncturedEquiv_coeff]
      exact (Algebra.smul_def _ _).symm

variable [Fintype ι]

@[simp] theorem puncturedEquiv_p (β : ι → ℤ) :
    puncturedEquiv A u (p (axis A 1) β) = p (axis A (u : R)) β :=
  pairMap_p (stretch (u : R) r).toRingHom (stretch_axis (u : R) A) β

/-- The actual ring isomorphism acts diagonally on normal forms. -/
theorem puncturedEquiv_word (β : ι → ℤ) (k : Slots r → ℕ) :
    puncturedEquiv A u (word (axis A 1) β k) =
      ((u : R) ^ (∑ j : Fin r, k j.succ.succ)) • word (axis A (u : R)) β k := by
  rw [word, puncturedEquiv_smul, puncturedEquiv_p, stretch_monomial, smul_assoc, word]

theorem puncturedEquiv_standard (β : ι → ℤ) (D : ℕ)
    (k : BasisIndex (r+1) (slack β) D) :
    puncturedEquiv A u (standard (axis A 1) β D k) =
      ((u : R) ^ (∑ j : Fin r, k.val j.succ.succ)) • standard (axis A (u : R)) β D k :=
  puncturedEquiv_word A u β k.val

/-- Every weight and degree piece is carried onto the same piece of the
unit fibre, since its basis vectors are multiplied by units. -/
theorem puncturedEquiv_map_piece (β : ι → ℤ) (D : ℕ) :
    Submodule.map (puncturedAlgEquiv A u).toLinearEquiv.toLinearMap (piece (axis A 1) β D) =
      piece (axis A (u : R)) β D := by
  apply le_antisymm
  · rw [piece_eq_span _ (axis_linear A 1), Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    change puncturedEquiv A u (standard (axis A 1) β D k) ∈ _
    rw [puncturedEquiv_standard]
    exact Submodule.smul_mem _ _ (standard_mem _ _ _ _)
  · rw [piece_eq_span _ (axis_linear A (u : R))]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    let e := ∑ j : Fin r, k.val j.succ.succ
    apply Submodule.mem_map.mpr
    refine ⟨(↑(u⁻¹) ^ e : R) • standard (axis A 1) β D k,
      Submodule.smul_mem _ _ (standard_mem _ _ _ _), ?_⟩
    rw [map_smul]
    change (↑(u⁻¹) ^ e : R) • puncturedEquiv A u (standard (axis A 1) β D k) = _
    rw [puncturedEquiv_standard, smul_smul, ← mul_pow, u.inv_mul, one_pow, one_smul]

/-- The induced linear equivalence on the two submodules. -/
def puncturedPieceEquiv (β : ι → ℤ) (D : ℕ) :
    piece (axis A 1) β D ≃ₗ[R] piece (axis A (u : R)) β D :=
  (puncturedAlgEquiv A u).toLinearEquiv.ofSubmodules _ _ (puncturedEquiv_map_piece A u β D)

@[simp] theorem puncturedPieceEquiv_apply (β : ι → ℤ) (D : ℕ)
    (x : piece (axis A 1) β D) :
    (puncturedPieceEquiv A u β D x).val = puncturedEquiv A u x.val := rfl

/-- In the bases of the graded pieces the diagonal entries are the
indicated powers of the same unit, without any change of index. -/
theorem puncturedPieceEquiv_pieceBasis (β : ι → ℤ) (D : ℕ)
    (k : BasisIndex (r + 1) (slack β) D) :
    puncturedPieceEquiv A u β D (pieceBasis _ (axis_linear A 1) β D k) =
      ((u : R) ^ (∑ j : Fin r, k.val j.succ.succ)) •
        pieceBasis _ (axis_linear A (u : R)) β D k := by
  apply Subtype.ext
  rw [puncturedPieceEquiv_apply, pieceBasis_apply, Submodule.coe_smul_of_tower,
    pieceBasis_apply, puncturedEquiv_standard]

end Cutting.Degeneration

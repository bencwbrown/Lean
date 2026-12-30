module

public import Cutting.Degeneration.Graded

/-!
# The central fibre as a semigroup algebra

The exponent of q in a product has two contributions. The explicit q powers
add and each newly formed pair contributes one more. Their sum is exactly
the exponent recovered from the sum of the retained labels. This is an
identity in the pair quotient, hence also in the graded subalgebra.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric MvPolynomial

variable {ι M R : Type} [Fintype ι] [AddCommGroup M] [CommRing R] {n r : ℕ}

/-- The carry fills exactly the gap between the two original q exponents
and the q exponent of the product. -/
theorem complete_add (β γ : ι → ℤ) (D E : ℕ) (k l : Fin n → ℕ)
    (hk : slack β + ∑ j, k j ≤ D) (hl : slack γ + ∑ j, l j ≤ E) :
    exps (complete β D k) + exps (complete γ E l) +
      Finsupp.single 0 (commonExp (minimalExp β + minimalExp γ)).degree =
      exps (complete (β + γ) (D + E) (k + l)) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · have h := slack_carry β γ
    simp only [add_apply, exps_apply, complete, Fin.cons_zero, Finsupp.single_eq_same,
      Pi.add_apply, Finset.sum_add_distrib]
    omega
  · simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)]

variable (F : ι → Coeff R n)

theorem central_word_mul (h₀ : ∀ i, F i = X 0)
    (β γ : ι → ℤ) (D E : ℕ) (k l : Fin n → ℕ)
    (hk : slack β + ∑ j, k j ≤ D) (hl : slack γ + ∑ j, l j ≤ E) :
    word F β (complete β D k) * word F γ (complete γ E l) =
      word F (β + γ) (complete (β + γ) (D + E) (k + l)) := by
  rw [word_mul, word]
  simp only [h₀]
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum,
    X_pow_eq_monomial, monomial_mul_monomial, mul_one, complete_add β γ D E k l hk hl]

variable (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

theorem central_term_mul (h₀ : ∀ i, F i = X 0) (a b : labelCone L lam d n) :
    term F L lam d a * term F L lam d b = term F L lam d (a + b) := by
  let v := labelConeEquiv L lam d n a
  let w := labelConeEquiv L lam d n b
  have ha : a.val = natLabel v.val.1 v.val.2.1 v.val.2.2 :=
    (natLabel_of_mem_labelCone L lam d a.val a.property).symm
  have hb : b.val = natLabel w.val.1 w.val.2.1 w.val.2.2 :=
    (natLabel_of_mem_labelCone L lam d b.val b.property).symm
  have hab : (a+b).val = natLabel (v.val.1+w.val.1) (v.val.2.1+w.val.2.1)
      (v.val.2.2+w.val.2.2) := by
    change a.val + b.val = _
    rw [ha, hb, natLabel_add]
  rw [term_nat F L lam d a ha, term_nat F L lam d b hb, term_nat F L lam d (a+b) hab]
  simp only [entry, AddMonoidAlgebra.single_mul_single, Nat.cast_add, labelWeight_add, add_mul]
  exact congrArg (AddMonoidAlgebra.single _)
    (central_word_mul F h₀ _ _ _ _ _ _ v.property w.property)

variable (hF : ∀ i, (F i).IsHomogeneous 1) (hL : Function.Injective L)

/-- Identify the free modules using the common set of labels. -/
def labelLinear :
    AddMonoidAlgebra R (labelCone L lam d n) ≃ₗ[R] ray F L lam d hF :=
  (AddMonoidAlgebra.basis _ R).equiv (rayBasis F L lam d hF hL) (Equiv.refl _)

theorem labelLinear_single (a : labelCone L lam d n) :
    labelLinear F L lam d hF hL (AddMonoidAlgebra.single a 1) =
      rayBasis F L lam d hF hL a :=
  Module.Basis.equiv_apply _ _ _ _

theorem labelLinear_mul (h₀ : ∀ i, F i = X 0)
    (u v : AddMonoidAlgebra R (labelCone L lam d n)) :
    labelLinear F L lam d hF hL (u * v) =
      labelLinear F L lam d hF hL u * labelLinear F L lam d hF hL v := by
  induction u using AddMonoidAlgebra.induction_on with
  | add _ _ hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | smul c _ hx => rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]
  | of a =>
    induction v using AddMonoidAlgebra.induction_on with
    | add _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | smul c _ hx => rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]
    | of b =>
      let e := labelLinear F L lam d hF hL
      change e (AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single b 1) =
        e (AddMonoidAlgebra.single a 1) * e (AddMonoidAlgebra.single b 1)
      simp only [e, AddMonoidAlgebra.single_mul_single, one_mul, labelLinear_single]
      apply Subtype.ext
      change (rayBasis F L lam d hF hL (a+b)).val =
        (rayBasis F L lam d hF hL a).val * (rayBasis F L lam d hF hL b).val
      rw [rayBasis_apply, rayBasis_apply, rayBasis_apply, central_term_mul F L lam d h₀]

/-- Algebraic central-fibre identification of Theorem 2.1. -/
def centralEquiv (A : ι → Fin r → R) (hL : Function.Injective L) :
    AddMonoidAlgebra R (labelCone L lam d (r+1)) ≃ₐ[R]
      ray (axis A 0) L lam d (axis_linear A 0) :=
  AlgEquiv.ofLinearEquiv (labelLinear _ L lam d (axis_linear A 0) hL)
    (labelLinear_mul _ L lam d (axis_linear A 0) hL (axis_zero A))

theorem centralEquiv_single (A : ι → Fin r → R) (hL : Function.Injective L)
    (a : labelCone L lam d (r+1)) :
    (centralEquiv L lam d A hL (AddMonoidAlgebra.single a 1)).val =
      term (axis A 0) L lam d a := by
  change (labelLinear _ L lam d (axis_linear A 0) hL _).val = _
  rw [labelLinear_single, rayBasis_apply]

end Cutting.Degeneration

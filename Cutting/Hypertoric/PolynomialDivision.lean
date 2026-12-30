module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Divisibility in the auxiliary variable for Part II, Theorem 5.6(i)

On a single weight space the auxiliary variable occurs with just one
exponent. Evaluation at one recovers divisibility of the coefficients,
and comparison of degrees rules out a negative exponent in the quotient.
-/

@[expose] public section

namespace Cutting.Hypertoric

open Polynomial

/-- Transfer the fixed-denominator criterion for a pair of coefficients
to the corresponding monomials in the auxiliary variable. -/
theorem monomial_dvd_of_powers {A : Type*} [CommRing A] [IsDomain A]
    (i j : ℕ) (a b : A) (hb : b ≠ 0)
    (hroot : (∃ M : ℕ, ∀ k : ℕ, b ^ k ∣ b ^ M * a ^ k) → b ∣ a)
    (h : ∃ M : ℕ, ∀ k : ℕ,
      (monomial i b) ^ k ∣ (monomial i b) ^ M * (monomial j a) ^ k) :
    monomial i b ∣ monomial j a := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨M, hM⟩ := h
  have hdvd : b ∣ a := by
    apply hroot
    refine ⟨M, fun k => ?_⟩
    simpa only [coe_evalRingHom, eval_mul, eval_pow, eval_monomial, one_pow, mul_one]
      using map_dvd (evalRingHom (1 : A)) (hM k)
  have hij : i ≤ j := by
    let k := M * i + 1
    have hbM := pow_ne_zero M (mt (monomial_eq_zero_iff b i).mp hb)
    have hak := pow_ne_zero k (mt (monomial_eq_zero_iff a j).mp ha)
    have hle := natDegree_le_of_dvd (hM k) (mul_ne_zero hbM hak)
    rw [natDegree_mul hbM hak, natDegree_pow, natDegree_pow, natDegree_pow,
      natDegree_monomial_eq i hb, natDegree_monomial_eq j ha] at hle
    by_contra! hlt
    have hgap := Nat.mul_le_mul_left k (show j + 1 ≤ i from hlt)
    rw [Nat.mul_add, Nat.mul_one] at hgap
    omega
  obtain ⟨c, rfl⟩ := hdvd
  exact ⟨monomial (j - i) c, by rw [monomial_mul_monomial, Nat.add_sub_of_le hij]⟩

end Cutting.Hypertoric

module

public import Mathlib.Basic.ExistsUnique
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Group.Basic

/-!
Both constructions fix the difference of two non-negative exponents. Removing
as many pairs as possible leaves the same distinguished monomial in each case.
-/

@[expose] public section

namespace Cutting

/-- The exponents left after removing all common pairs. -/
theorem split_exponents {a b : ℕ} {q : ℤ} (h : (a : ℤ) - b = q) :
    a = q.toNat + min a b ∧ b = (-q).toNat + min a b := by
  omega

theorem unique_extra {a b : ℕ} {q : ℤ} (h : (a : ℤ) - b = q) :
    ∃! s : ℕ, a = q.toNat + s ∧ b = (-q).toNat + s := by
  refine ⟨min a b, split_exponents h, ?_⟩
  intro s hs
  omega

/-- The coefficients of the monomials play no role in this identity. -/
theorem factor_monomial {M : Type*} [CommMonoid M] (u v : M)
    {a b : ℕ} {q : ℤ} (h : (a : ℤ) - b = q) :
    u ^ a * v ^ b = (u ^ q.toNat * v ^ (-q).toNat) * (u * v) ^ min a b := by
  obtain ⟨ha, hb⟩ := split_exponents h
  rw [mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add, ← ha, ← hb]

end Cutting

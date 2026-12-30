module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Clearing a fixed denominator in Part II, Theorem 5.6(i)

The same nonzero element clears every power of a fraction. At a prime p,
any excess in the multiplicity of the denominator would grow with the power
and eventually exceed the multiplicity of p in this fixed element.
-/

@[expose] public section

namespace Cutting.Hypertoric

/-- A fixed nonzero multiplier cannot compensate for a missing prime factor
in every power. We apply this to the polynomial ring on the moment kernel. -/
theorem dvd_of_pow_dvd_mul_pow {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {a b c : A} (hc : c ≠ 0)
    (h : ∀ k : ℕ, b ^ k ∣ c * a ^ k) : b ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  have hb : b ≠ 0 := by
    intro hb
    have h₁ := h 1
    rw [hb, pow_one, pow_one, zero_dvd_iff] at h₁
    exact mul_ne_zero hc ha h₁
  refine (UniqueFactorizationMonoid.dvd_iff_multiplicity_le hb ha).mpr ?_
  intro p hp
  let k := multiplicity p c + 1
  have hca := mul_ne_zero hc (pow_ne_zero k ha)
  have hle := (UniqueFactorizationMonoid.dvd_iff_multiplicity_le
    (pow_ne_zero k hb) hca).mp (h k) p hp
  rw [multiplicity_pow hp, multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp hca),
    multiplicity_pow hp] at hle
  by_contra! hlt
  have hgap := Nat.mul_le_mul_left k (show multiplicity p a + 1 ≤ multiplicity p b from hlt)
  rw [Nat.mul_add, Nat.mul_one] at hgap
  omega

end Cutting.Hypertoric

module

public import Cutting.Exponents
public import Mathlib.Algebra.GroupWithZero.Basic

/-!
# Semiprojective Algebraic Cutting

The weight calculation of Lemma 1.3 and the monomial identities of §4.
Here `u` has weight −1, `v` has weight +1 and the base parameter is `u * v`.
-/

@[expose] public section

namespace Cutting

def shifted (m : ℕ) (d w : ℤ) : ℤ := w - m * d

/-- Equation (1.4) for the positive cut, including tensor degree zero. -/
theorem positive_cut_iff (m : ℕ) (d w : ℤ) (l : ℕ) :
    shifted m d w + l = 0 ↔ w ≤ m * d ∧ l = (m * d - w).toNat := by
  unfold shifted
  omega

/-- Reversing the sign reverses the inequality. -/
theorem negative_cut_iff (m : ℕ) (d w : ℤ) (l : ℕ) :
    shifted m d w - l = 0 ↔ m * d ≤ w ∧ l = (w - m * d).toNat := by
  unfold shifted
  omega

namespace TwoCut

/-- The distinguished monomial for a coefficient of shifted weight `q`. -/
def e {M : Type*} [CommMonoid M] (u v : M) (q : ℤ) : M :=
  u ^ q.toNat * v ^ (-q).toNat

/-- The monomial calculation in the proof of Proposition 4.1. -/
theorem invariant_factor {M : Type*} [CommMonoid M] (u v : M)
    {a b : ℕ} {q : ℤ} (h : q - a + b = 0) :
    u ^ a * v ^ b = e u v q * (u * v) ^ min a b :=
  factor_monomial u v (q := q) (by omega)

/-- How many copies of `u * v` can we remove from `e u v q * e u v r`? -/
def overlap (q r : ℤ) : ℕ :=
  min (q.toNat + r.toNat) ((-q).toNat + (-r).toNat)

/-- The doubled form also proves that the numerator in (4.5) is even. -/
theorem twice_overlap (q r : ℤ) :
    2 * overlap q r + (q + r).natAbs = q.natAbs + r.natAbs := by
  unfold overlap
  omega

theorem overlap_pos_iff (q r : ℤ) :
    0 < overlap q r ↔ (q < 0 ∧ 0 < r) ∨ (r < 0 ∧ 0 < q) := by
  unfold overlap
  omega

/-- Equation (4.5), with the coefficients suppressed. -/
theorem e_mul_e {M : Type*} [CommMonoid M] (u v : M) (q r : ℤ) :
    e u v q * e u v r =
      e u v (q + r) * (u * v) ^ ((q.natAbs + r.natAbs - (q + r).natAbs) / 2) := by
  have hk : (q.natAbs + r.natAbs - (q + r).natAbs) / 2 = overlap q r := by
    have := twice_overlap q r
    omega
  rw [hk, e, e, mul_mul_mul_comm, ← pow_add, ← pow_add]
  exact invariant_factor u v (q := q + r) (by omega)

/-- On the special fibre, opposite strict signs force the product to vanish. -/
theorem special_fibre {M : Type*} [CommMonoidWithZero M] {u v : M} (ht : u * v = 0)
    {q r : ℤ} (h : (q < 0 ∧ 0 < r) ∨ (r < 0 ∧ 0 < q)) :
    e u v q * e u v r = 0 := by
  have hp := (overlap_pos_iff q r).mpr h
  have := twice_overlap q r
  rw [e_mul_e, ht, zero_pow (by omega), mul_zero]

/-- Proposition 4.4 on indices. Rees degree `p` fixes the exponent of `u`. -/
theorem rees_index_iff (q : ℤ) (a p : ℕ) :
    q - a + p = 0 ↔ -(p : ℤ) ≤ q ∧ a = (p + q).toNat := by
  omega

end TwoCut
end Cutting

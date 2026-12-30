module

public import Cutting.Degeneration.PairTangent
import Mathlib.Tactic.Ring

/-!
# Lifting a product velocity and a real moment velocity

The denominator is the sum of the squared moduli. A nonzero member of
the pair suffices, even when the product is zero. For a radial product
velocity at fixed moment, the variation of the cutting moment is
nonnegative and is positive exactly away from a zero of the product.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

/-- The derivative of the half squared modulus in direction u. -/
def dot (z u : ℂ) : ℝ := (star z * u).re

theorem coordMoment_dot (z a : ℂ) : fderiv ℝ coordMoment z a = dot z a := by
  rw [coordMoment_fderiv, dot, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  rfl

theorem dot_self (z : ℂ) : dot z z = Complex.normSq z := by
  rw [dot, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- Cutting velocity of the pair when the product is scaled radially. -/
def speed (z w : ℂ) : ℝ :=
  Complex.normSq (z * w) / (Complex.normSq z + Complex.normSq w)

private theorem denominator_pos {z w : ℂ} (hn : z ≠ 0 ∨ w ≠ 0) :
    0 < Complex.normSq z + Complex.normSq w := by
  rcases hn with h | h
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg w)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (Complex.normSq_pos.mpr h)

theorem speed_nonneg (z w : ℂ) : 0 ≤ speed z w :=
  div_nonneg (Complex.normSq_nonneg _)
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

theorem speed_pos {z w : ℂ} (hn : z * w ≠ 0) : 0 < speed z w :=
  div_pos (Complex.normSq_pos.mpr hn) (denominator_pos (.inl (left_ne_zero_of_mul hn)))

/-- Lift both prescribed velocities and record the resulting variation
of the w moment. No phase choices or divisions by z or w occur. -/
theorem pair_velocity {z w : ℂ} (hn : z ≠ 0 ∨ w ≠ 0) (p : ℂ) (m : ℝ) :
    ∃ a b : ℂ, w * a + z * b = p ∧ dot z a - dot w b = m ∧
      dot w b = (dot (z * w) p - Complex.normSq w * m) /
        (Complex.normSq z + Complex.normSq w) := by
  let S := Complex.normSq z + Complex.normSq w
  have hs : S ≠ 0 := (denominator_pos hn).ne'
  have hz : star z * z = (Complex.normSq z : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  have hw : star w * w = (Complex.normSq w : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  refine ⟨(star w * p + z * m) / (S : ℂ), (star z * p - w * m) / (S : ℂ), ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff (Complex.ofReal_ne_zero.mpr hs)]
    unfold S
    rw [Complex.ofReal_add, ← hz, ← hw]
    ring
  · rw [dot, dot, ← mul_div_assoc, ← mul_div_assoc, ← Complex.sub_re, ← sub_div,
      Complex.div_ofReal_re, div_eq_iff hs]
    have he : star z * (star w * p + z * m) - star w * (star z * p - w * m) =
        (m : ℂ) * S := by
      unfold S
      rw [Complex.ofReal_add, ← hz, ← hw]
      ring
    rw [he, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [dot, ← mul_div_assoc, Complex.div_ofReal_re, mul_sub, ← mul_assoc,
      ← mul_assoc, hw, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re,
      dot, star_mul]

theorem pair_lift {z w : ℂ} (hn : z ≠ 0 ∨ w ≠ 0) (p : ℂ) (m : ℝ) :
    ∃ a b : ℂ, w * a + z * b = p ∧ dot z a - dot w b = m := by
  obtain ⟨a, b, hp, hm, _⟩ := pair_velocity hn p m
  exact ⟨a, b, hp, hm⟩

theorem pair_radial {z w : ℂ} (hn : z ≠ 0 ∨ w ≠ 0) :
    ∃ a b : ℂ, w * a + z * b = z * w ∧ dot z a - dot w b = 0 ∧ dot w b = speed z w := by
  obtain ⟨a, b, hp, hm, hv⟩ := pair_velocity hn (z * w) 0
  rw [dot_self, mul_zero, sub_zero] at hv
  exact ⟨a, b, hp, hm, hv⟩

end Cutting.Degeneration.Transport

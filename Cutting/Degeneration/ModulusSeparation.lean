module

public import Cutting.Degeneration.MomentSupport
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Neutral monomials separate moduli at a balanced point

The logarithmic difference of the moduli pairs trivially with both
mass vectors. Subtracting the two pairings gives a sum of nonnegative
terms with zero contribution from the tag. Strict monotonicity gives
all other moduli, and one final pairing recovers the tag modulus.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {I J : Type} [Fintype I] {W : J → Option I → ℤ} {x y : Option I → ℂ}

private theorem support_mono (hx : x none ≠ 0) (hxW : Balanced W x)
    (hm : SameMonomials W x y) {i : Option I} (hi : x i ≠ 0) : y i ≠ 0 := by
  obtain ⟨n,hn,hs⟩ := balanced_support hx hxW
  have h := support_monomial_ne_zero (x := x) (n := n) fun j => (hs j).mp
  rw [hm n hn] at h
  intro hz
  have he := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  exact he (by rw [hz,zero_pow ((hs i).mpr hi).ne'])

private theorem monomial_log {n : Option I → ℕ} (hx : (∏ i, x i ^ n i) ≠ 0) :
    Real.log ‖∏ i, x i ^ n i‖ = ∑ i, (n i : ℝ) * Real.log ‖x i‖ := by
  rw [Complex.norm_prod,Real.log_prod
    (fun i hi => norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mp hx i hi))]
  simp only [norm_pow,Real.log_pow]

private theorem mass_pairing (hx : x none ≠ 0) (hxW : Balanced W x)
    (hm : SameMonomials W x y) :
    ∑ i, mass x i * (Real.log ‖x i‖ - Real.log ‖y i‖) = 0 := by
  apply integral_support_pairing W (mass x) (mass_nonneg x) hxW
  intro n hn hs
  have hx' := support_monomial_ne_zero (x := x) (n := n) fun i h =>
    (mass_pos_iff hx i).mp ((hs i).mp h)
  have hy' : (∏ i, y i ^ n i) ≠ 0 := (hm n hn).symm.trans_ne hx'
  simp only [mul_sub, Finset.sum_sub_distrib,← monomial_log hx',← monomial_log hy',hm n hn,
    sub_self]

private theorem log_coercive {u v : ℂ} (h : u ≠ 0 ↔ v ≠ 0) (hne : ‖u‖ ≠ ‖v‖) :
    0 < (Complex.normSq u / 2 - Complex.normSq v / 2) * (Real.log ‖u‖ - Real.log ‖v‖) := by
  have hu : u ≠ 0 := by
    intro hu
    have hv : v = 0 := not_not.mp fun hn => (h.mpr hn) hu
    exact hne (by rw [hu,hv])
  have hv := norm_pos_iff.mpr (h.mp hu)
  have hu' := norm_pos_iff.mpr hu
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  rcases hne.lt_or_gt with ht | ht
  · exact mul_pos_of_neg_of_neg
      (sub_neg.mpr (div_lt_div_of_pos_right ((sq_lt_sq₀ hu'.le hv.le).mpr ht) zero_lt_two))
      (sub_neg.mpr (Real.log_lt_log hu' ht))
  · exact mul_pos
      (sub_pos.mpr (div_lt_div_of_pos_right ((sq_lt_sq₀ hv.le hu'.le).mpr ht) zero_lt_two))
      (sub_pos.mpr (Real.log_lt_log hv ht))

theorem modulus_separation (W : J → Option I → ℤ) (x y : Option I → ℂ)
    (hx : x none ≠ 0) (hy : y none ≠ 0) (hxW : Balanced W x) (hyW : Balanced W y)
    (hm : SameMonomials W x y) : ∀ i, ‖x i‖ = ‖y i‖ := by
  have hm' : SameMonomials W y x := fun n hn => (hm n hn).symm
  have hs (i : Option I) : x i ≠ 0 ↔ y i ≠ 0 :=
    ⟨support_mono hx hxW hm,support_mono hy hyW hm'⟩
  let b := fun i => Real.log ‖x i‖ - Real.log ‖y i‖
  have h₁ : ∑ i, mass x i * b i = 0 := mass_pairing hx hxW hm
  have h₂ : ∑ i, mass y i * b i = 0 := by
    have h := congrArg Neg.neg (mass_pairing hy hyW hm')
    simpa only [b,← Finset.sum_neg_distrib,← mul_neg,neg_sub,neg_zero] using h
  have h₃ : ∑ i, (mass x i - mass y i) * b i = 0 := by
    simp only [sub_mul,Finset.sum_sub_distrib,h₁,h₂,sub_zero]
  rw [Fintype.sum_option,show mass x none - mass y none = 0 from sub_self (1 : ℝ),
    zero_mul, zero_add] at h₃
  have hn (i : I) (h : ‖x (some i)‖ ≠ ‖y (some i)‖) :
      0 < (mass x (some i) - mass y (some i)) * b (some i) := log_coercive (hs _) h
  have hp (i : I) (_ : i ∈ Finset.univ) :
      0 ≤ (mass x (some i) - mass y (some i)) * b (some i) := by
    by_cases h : ‖x (some i)‖ = ‖y (some i)‖
    · simp [b,h]
    exact (hn i h).le
  have he (i : I) : ‖x (some i)‖ = ‖y (some i)‖ := by
    by_contra h
    exact (hn i h).ne' ((Finset.sum_eq_zero_iff_of_nonneg hp).mp h₃ i (Finset.mem_univ i))
  intro i
  cases i with
  | some i => exact he i
  | none =>
    apply Real.log_injOn_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
    simp only [Fintype.sum_option,b,he,sub_self,mul_zero,Finset.sum_const_zero,add_zero,
      show mass x none = 1 from rfl,one_mul] at h₁
    exact sub_eq_zero.mp h₁

end Cutting.Degeneration

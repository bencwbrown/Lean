module

public import Cutting.Degeneration.PairPoint
public import Cutting.Degeneration.Cone
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Evaluating a semi-invariant under the complex torus

On a raw monomial each pair contributes a power of the ratio character
and a power of the rotation. The pair relations allow zero coordinates,
so we cancel only the torus parameters. The two factors on the tag
compensate for the linearisation and the rotation degree.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric AddMonoidAlgebra

variable {ι M : Type} [Fintype ι] [AddCommGroup M] {n : ℕ}
  (F : ι → Coeff ℂ n) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)
  (z : (ι ⊕ ι) → ℂ) (q : Fin (n+1) → ℂ)
  (h : ∀ i, z (.inl i) * z (.inr i) = MvPolynomial.eval q (F i)) (b : ℂ)
  (z' : (ι ⊕ ι) → ℂ) (q' : Fin (n+1) → ℂ)
  (h' : ∀ i, z' (.inl i) * z' (.inr i) = MvPolynomial.eval q' (F i)) (b' : ℂ)
  (r : ι → ℂ) (γ : ℂ) (hr : ∀ i, r i ≠ 0) (hγ : γ ≠ 0)
  (hL : ∀ v, ∏ i, r i ^ (L v i) = 1)
  (hz : ∀ i, z' (.inl i) = r i * z (.inl i))
  (hw : ∀ i, z' (.inr i) = γ / r i * z (.inr i))
  (hq : ∀ j, q' j = γ * q j)
  (hb : b' = (∏ i, r i ^ lam i)⁻¹ * (γ ^ d)⁻¹ * b)

include h hr hz hw hq in
omit [Fintype ι] in
theorem pair_relation_scale (hF : ∀ i, (F i).IsHomogeneous 1) (i : ι) :
    z' (.inl i) * z' (.inr i) = MvPolynomial.eval q' (F i) := by
  have he : q' = γ • q := funext hq
  rw [hz, hw, he, (hF i).eval_smul, pow_one, ← h, mul_mul_mul_comm, mul_div_cancel₀ _ (hr i)]

include hr hz hw in
private theorem pair_coord_scale (e : (ι ⊕ ι) →₀ ℕ) :
    (∏ i, z' i ^ e i) =
      ((∏ i, r i ^ difference e i) * γ ^ rotationDegree e) * (∏ i, z i ^ e i) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, rotationDegree,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hz, hw, mul_pow, mul_pow, div_pow, difference, zpow_sub₀ (hr i),
    zpow_natCast, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]
  ring

include hr hL in
private theorem pair_label_scale (m : ℕ) (v : M) :
    (∏ i, r i ^ labelWeight L lam m v i) = (∏ i, r i ^ lam i)^m := by
  calc
    _ = ∏ i, (r i ^ lam i) ^ m * r i ^ L v i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [labelWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zpow_add₀ (hr i),
        zpow_mul', zpow_natCast]
    _ = _ := by rw [Finset.prod_mul_distrib, hL, mul_one, Finset.prod_pow]

include hq in
omit [Fintype ι] in
private theorem pair_coeff_scale (k : Fin (n+1) →₀ ℕ) :
    (∏ j, q' j ^ k j) = γ ^ k.degree * (∏ j, q j ^ k j) := by
  simp only [hq, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_eq_sum]

private theorem pair_cancel_scale (X Y A B b : ℂ) (m p q d : ℕ) (h : p+q = m*d)
    (hx : X ≠ 0) (hy : Y ≠ 0) :
    (X^m * Y^p * A) * (Y^q * B) * (X⁻¹ * (Y^d)⁻¹ * b)^m = A * B * b^m := by
  calc
    _ = (X^m * (Y^p * Y^q) * (X⁻¹ * (Y^d)⁻¹ * b)^m) * (A * B) := by ac_rfl
    _ = _ := by
      rw [← pow_add, h, pow_mul', ← mul_pow, ← mul_pow, ← mul_assoc (X * Y^d),
        mul_mul_mul_comm X (Y^d) X⁻¹, mul_inv_cancel₀ hx, mul_inv_cancel₀ (pow_ne_zero d hy),
        one_mul, one_mul, mul_comm]

include hr hγ hL hz hw hq hb in
theorem pairPoint_raw_invariant (m : ℕ) (v : M) (e : (ι ⊕ ι) →₀ ℕ) (k : Fin (n+1) →₀ ℕ)
    (hβ : difference e = labelWeight L lam m v) (hD : rotationDegree e + k.degree = m*d) :
    pairPoint F z' q' h' b' (single m (raw F e k)) =
      pairPoint F z q h b (single m (raw F e k)) := by
  rw [pairPoint_raw, pairPoint_raw, pair_coord_scale z z' r γ hr hz hw,
    pair_coeff_scale q q' γ hq, hβ, pair_label_scale L lam r hr hL, hb]
  exact pair_cancel_scale _ _ _ _ _ _ _ _ _ hD
    (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hr i)) hγ

end Cutting.Degeneration

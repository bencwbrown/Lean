module

public import Cutting.Hypertoric.ResidualWeights

/-!
# Monomial charts on the moment fibre

We use the minimal monomial pℓ as the equation defining a principal open.
When ℓ and t lie in a common closed orthant, p(ℓ) p(t) = p(ℓ+t). Thus division by
pₜ on that chart simply reverses a shift of the exponent difference.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Compatibility of the signs prevents extra factors of zᵢwᵢ. -/
theorem minimalExp_add_of_compatible (ℓ t : ι → ℤ)
    (h : ∀ i, (0 ≤ ℓ i ∧ 0 ≤ t i) ∨ (ℓ i ≤ 0 ∧ t i ≤ 0)) :
    minimalExp ℓ + minimalExp t = minimalExp (ℓ + t) := by
  ext (i | i)
  · change (ℓ i).toNat + (t i).toNat = (ℓ i + t i).toNat
    have := h i
    omega
  · change (-ℓ i).toNat + (-t i).toNat = (-(ℓ i + t i)).toNat
    have := h i
    omega

/-- For every label over the nonnegative character ray we can choose a chart
in a common orthant. The shift by the lift ensures strictly positive degree
even in tensor degree zero. -/
theorem exists_compatible_chart {Y : Type*} [AddCommGroup Y]
    (iota : (ι → ℤ) →+ Y) (lam ℓ : ι → ℤ) (m : ℕ)
    (h : iota ℓ = m • iota lam) :
    ∃ (t : ι → ℤ) (d : ℕ), 0 < d ∧ iota t = d • iota lam ∧
      ∀ i, (0 ≤ ℓ i ∧ 0 ≤ t i) ∨ (ℓ i ≤ 0 ∧ t i ≤ 0) := by
  let k := ∑ i, (lam i).natAbs
  refine ⟨k • ℓ + lam, k * m + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [map_add, map_nsmul, h, succ_nsmul, mul_smul]
  · intro i
    have hbound : (lam i).natAbs ≤ k :=
      Finset.single_le_sum_of_canonicallyOrdered
        (f := fun j => (lam j).natAbs) (Finset.mem_univ i)
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    rcases lt_trichotomy 0 (ℓ i) with hi | hi | hi
    · have hmul := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ ℓ i by omega) (Int.natCast_nonneg k)
      rw [mul_one] at hmul
      omega
    · omega
    · have hmul := mul_le_mul_of_nonneg_left (show ℓ i ≤ -1 by omega) (Int.natCast_nonneg k)
      rw [mul_neg_one] at hmul
      omega

omit [Fintype ι] in
/-- Localising at a chart allows arbitrary powers of its defining monomial. -/
theorem compatible_nsmul (ℓ t : ι → ℤ)
    (h : ∀ i, (0 ≤ ℓ i ∧ 0 ≤ t i) ∨ (ℓ i ≤ 0 ∧ t i ≤ 0)) (k : ℕ) :
    ∀ i, (0 ≤ ℓ i ∧ 0 ≤ (k • t) i) ∨ (ℓ i ≤ 0 ∧ (k • t) i ≤ 0) := by
  intro i
  rw [Pi.smul_apply]
  rcases h i with ⟨hl, ht⟩ | ⟨hl, ht⟩
  · exact Or.inl ⟨hl, nsmul_nonneg ht k⟩
  · exact Or.inr ⟨hl, nsmul_nonpos ht k⟩

variable (J : Ideal (MvPolynomial ι K))

/-- The class of the minimal monomial in the coordinate ring of the fibre. -/
def chartMonomial (ℓ : ι → ℤ) : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J :=
  Ideal.Quotient.mk (extendedIdeal J) (monomial (minimalExp ℓ) 1)

@[simp] theorem chartMonomial_zero : chartMonomial J 0 = 1 := by
  have h : minimalExp (0 : ι → ℤ) = 0 := by ext (i | i) <;> rfl
  rw [chartMonomial, h, ← MvPolynomial.one_def, map_one]

theorem chartMonomial_mul_of_compatible (ℓ t : ι → ℤ)
    (h : ∀ i, (0 ≤ ℓ i ∧ 0 ≤ t i) ∨ (ℓ i ≤ 0 ∧ t i ≤ 0)) :
    chartMonomial J ℓ * chartMonomial J t = chartMonomial J (ℓ + t) := by
  unfold chartMonomial
  rw [← map_mul, monomial_mul_monomial, one_mul, minimalExp_add_of_compatible ℓ t h]

theorem chartMonomial_pow (ℓ : ι → ℤ) (k : ℕ) :
    chartMonomial J ℓ ^ k = chartMonomial J (k • ℓ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, succ_nsmul]
    apply chartMonomial_mul_of_compatible
    intro i
    rw [Pi.smul_apply]
    rcases le_total 0 (ℓ i) with hi | hi
    · exact Or.inl ⟨nsmul_nonneg hi k, hi⟩
    · exact Or.inr ⟨nsmul_nonpos hi k, hi⟩

theorem weightClass_eq_chartMonomial_mul (ℓ : ι → ℤ) (f : MvPolynomial ι K) :
    weightClass J ℓ f =
      chartMonomial J ℓ * Ideal.Quotient.mk (extendedIdeal J) (hMap K f) :=
  map_mul (Ideal.Quotient.mk (extendedIdeal J)) _ _

theorem weightClass_add_of_compatible (ℓ t : ι → ℤ)
    (h : ∀ i, (0 ≤ ℓ i ∧ 0 ≤ t i) ∨ (ℓ i ≤ 0 ∧ t i ≤ 0)) (f : MvPolynomial ι K) :
    weightClass J (ℓ + t) f = chartMonomial J t * weightClass J ℓ f := by
  rw [weightClass_eq_chartMonomial_mul, ← chartMonomial_mul_of_compatible J ℓ t h,
    mul_comm (chartMonomial J ℓ), mul_assoc, ← weightClass_eq_chartMonomial_mul]

private theorem project_chart_term (ℓ : ι → ℤ) (m : (ι ⊕ ι) →₀ ℕ) (r : K) :
    weightProjector J ℓ (Ideal.Quotient.mk (extendedIdeal J) (monomial m r)) =
      if difference m = ℓ then Ideal.Quotient.mk (extendedIdeal J) (monomial m r) else 0 := by
  change weightClass J ℓ (extractWeight K ℓ (monomial m r)) = _
  rw [extractWeight_monomial]
  split
  · next h =>
    change Ideal.Quotient.mk (extendedIdeal J) (insertWeight K ℓ (monomial (commonExp m) r)) = _
    rw [insertWeight_monomial, recover_exponents h]
  · rw [map_zero]

/-- The exponent difference is additive, even for monomials whose signs differ. -/
theorem weightProjector_chartMonomial_mul (u t : ι → ℤ)
    (a : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :
    weightProjector J (u + t) (chartMonomial J t * a) =
      chartMonomial J t * weightProjector J u a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    unfold chartMonomial
    rw [← map_mul, monomial_mul_monomial, project_chart_term, project_chart_term,
      difference_add, difference_minimalExp, add_comm u t]
    simp only [add_right_inj]
    split
    · rw [← map_mul, monomial_mul_monomial]
    · rw [mul_zero]
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]

theorem chartMonomial_ne_zero [hp : (extendedIdeal J).IsPrime] (ℓ : ι → ℤ) :
    chartMonomial J ℓ ≠ 0 := by
  intro he
  have h : (1 : MvPolynomial ι K) ∈ J := by
    apply (weightClass_zero_iff J ℓ 1).mp
    rw [weightClass_eq_chartMonomial_mul, he, zero_mul]
  have h' := Ideal.mem_map_of_mem (hMap K).toRingHom h
  rw [map_one] at h'
  exact hp.one_notMem h'

/-- On a prime moment fibre these denominators can be cancelled. -/
theorem chartMonomial_cancel [(extendedIdeal J).IsPrime] (ℓ : ι → ℤ)
    {a b : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J}
    (h : chartMonomial J ℓ * a = chartMonomial J ℓ * b) : a = b :=
  mul_left_cancel₀ (chartMonomial_ne_zero J ℓ) h

end Cutting.Hypertoric

module

public import Cutting.Hypertoric.ChartExtension
public import Cutting.Hypertoric.PowerDivisibility

/-!
# Dividing a single weight component

Write a homogeneous fraction as a/b of weights u and t. If a fixed power
of b clears every (a/b)ᵏ, multiply that power by the corresponding power
of p_{−t} to get a denominator of weight zero. Projecting the divisibility
relations to weight ku then gives ordinary polynomial divisibilities in
the moment variables.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial

variable {ι K : Type*} [Fintype ι] [Field K] (J : Ideal (MvPolynomial ι K))

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J

theorem weightClass_pow (u : ι → ℤ) (f : MvPolynomial ι K) (k : ℕ) :
    weightClass J u f ^ k = weightClass J (k • u) (f ^ k) := by
  rw [weightClass_eq_chartMonomial_mul, weightClass_eq_chartMonomial_mul,
    mul_pow, chartMonomial_pow, map_pow, map_pow]

theorem weightClass_mul (u : ι → ℤ) (f p : MvPolynomial ι K) :
    weightClass J u (f * p) =
      weightClass J u f * Ideal.Quotient.mk (extendedIdeal J) (hMap K p) := by
  rw [weightClass_eq_chartMonomial_mul, weightClass_eq_chartMonomial_mul,
    map_mul, map_mul, mul_assoc]

/-- Projection shifts by the weight of the homogeneous factor. -/
theorem weightProjector_weightClass_mul (v t : ι → ℤ) (b : MvPolynomial ι K) (a : Q) :
    weightProjector J (v + t) (weightClass J t b * a) =
      weightClass J t b * weightProjector J v a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [weightClass_eq_chartMonomial_mul, mul_assoc, weightProjector_chartMonomial_mul,
    ← map_mul, mul_assoc]
  congr 1
  change weightClass J v (extractWeight K v (hMap K b * p)) =
    _ * weightClass J v (extractWeight K v p)
  rw [extractWeight_mul, mul_comm b, weightClass_mul, mul_comm]

/-- The coefficient r of b p_{u−t} includes any factors of hᵢ picked up by
multiplying monomials of opposite signs. -/
private theorem exists_chart_product (u t : ι → ℤ) (b : MvPolynomial ι K) :
    ∃ r, weightClass J t b * chartMonomial J (u - t) = weightClass J u r := by
  obtain ⟨r, hr⟩ := exists_weightClass J (t + (u - t))
    (chartMonomial J (u - t) * weightClass J t b)
  rw [weightProjector_chartMonomial_mul, weightProjector_class, extract_insert,
    add_sub_cancel, mul_comm] at hr
  exact ⟨r, hr⟩

/-- Keep just the possible weight k(u−t) of a quotient. -/
private theorem exists_coeff_power (u t : ι → ℤ) (f b r D : MvPolynomial ι K)
    (hr : weightClass J t b * chartMonomial J (u - t) = weightClass J u r)
    (k : ℕ) (h : weightClass J t b ^ k ∣ weightClass J 0 D * weightClass J u f ^ k) :
    ∃ p, weightClass J (k • u) (D * f ^ k) = weightClass J (k • u) (r ^ k * p) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨p, hp⟩ := exists_weightClass J (k • (u - t)) c
  refine ⟨p, ?_⟩
  have hleft : weightClass J 0 D * weightClass J u f ^ k =
      weightClass J (k • u) (D * f ^ k) := by
    rw [weightClass_eq_chartMonomial_mul, chartMonomial_zero, one_mul, mul_comm,
      weightClass_pow, mul_comm D, weightClass_mul]
  rw [hleft] at hc
  have hproj := congrArg (weightProjector J (k • (u - t) + k • t)) hc
  rw [weightClass_pow, weightProjector_weightClass_mul, hp, ← smul_add,
    sub_add_cancel, weightProjector_class, extract_insert] at hproj
  rw [hproj, ← weightClass_pow, weightClass_eq_chartMonomial_mul J (k • (u - t)),
    ← chartMonomial_pow, ← mul_assoc, ← mul_pow, hr, weightClass_pow, weightClass_mul]

variable {ρ : Type*} [Fintype ρ] {n : ℕ} {g : ρ → ι →₀ K}
  (hg : LinearIndependent K g) (hdim : Fintype.card ι = Fintype.card ρ + n)

local notation "I₀" => momentIdeal g

theorem weightClass_eq_iff_momentProjection_eq (u : ι → ℤ) (f p : MvPolynomial ι K) :
    weightClass I₀ u f = weightClass I₀ u p ↔
      momentProjection hg hdim f = momentProjection hg hdim p := by
  rw [← sub_eq_zero, ← map_sub, weightClass_zero_iff, ← momentProjection_eq_zero_iff hg hdim,
    map_sub, sub_eq_zero]

include hg hdim in
/-- A homogeneous fraction with a common denominator for all powers belongs
to the coordinate ring. This is the componentwise step in Part II, Theorem 5.6(i). -/
theorem weightClass_dvd_of_powers [(extendedIdeal I₀).IsPrime] (u t : ι → ℤ)
    (f b : MvPolynomial ι K) (hb : weightClass I₀ t b ≠ 0)
    (h : ∃ M : ℕ, ∀ k : ℕ, weightClass I₀ t b ^ k ∣
      weightClass I₀ t b ^ M * weightClass I₀ u f ^ k) :
    weightClass I₀ t b ∣ weightClass I₀ u f := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨r, hr⟩ := exists_chart_product I₀ u t b
  obtain ⟨D, hD⟩ := exists_chart_product I₀ 0 t b
  have hD' : momentProjection hg hdim (D ^ M) ≠ 0 := by
    rw [map_pow]
    apply pow_ne_zero
    rw [Ne, momentProjection_eq_zero_iff, ← weightClass_zero_iff I₀ 0, ← hD]
    exact mul_ne_zero hb (chartMonomial_ne_zero I₀ _)
  have hdvd : momentProjection hg hdim r ∣ momentProjection hg hdim f := by
    apply dvd_of_pow_dvd_mul_pow hD'
    intro k
    have hclear := dvd_mul_of_dvd_left (hM k) (chartMonomial I₀ (0 - t) ^ M)
    rw [mul_right_comm, ← mul_pow, hD, weightClass_pow I₀ 0, smul_zero] at hclear
    obtain ⟨p, hp⟩ := exists_coeff_power I₀ u t f b r (D ^ M) hr k hclear
    refine ⟨momentProjection hg hdim p, ?_⟩
    have hp' := (weightClass_eq_iff_momentProjection_eq hg hdim _ _ _).mp hp
    simpa only [map_mul, map_pow] using hp'
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨chartMonomial I₀ (u - t) *
    Ideal.Quotient.mk (extendedIdeal I₀) (hMap K (momentLift hg hdim q)), ?_⟩
  rw [← mul_assoc, hr, ← weightClass_mul, weightClass_eq_iff_momentProjection_eq hg hdim,
    map_mul, momentProjection_momentLift, hq]

end Cutting.Hypertoric

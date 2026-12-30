module

public import Cutting.Hypertoric.ChartMonomial
public import Cutting.Hypertoric.TorusCharacters

/-!
# Extension along the nonnegative character ray (Part II, Proposition 5.1)

On the chart D(p_d) write the section as a/p_d. Regularity on D(p_t)
means that some power of p_t clears its denominator. To remove the
denominator globally, choose a different t for each full weight of a.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J

/-- Full weight ℓ gives reducing character ι*ℓ. -/
theorem weightClass_mem (ℓ : ι → ℤ) (f : MvPolynomial ι K) :
    weightClass J ℓ f ∈ semiInvariant J iota (iota ℓ) := by
  have h := weightProjector_mem_semiInvariant J iota ℓ (weightClass J ℓ f)
  rwa [weightProjector_class, extract_insert] at h

theorem chartMonomial_mem (ℓ : ι → ℤ) :
    chartMonomial J ℓ ∈ semiInvariant J iota (iota ℓ) := by
  have h := weightClass_mem J iota ℓ 1
  rwa [weightClass_eq_chartMonomial_mul, map_one, map_one, mul_one] at h

theorem exists_weightClass (ℓ : ι → ℤ) (p : Q) :
    ∃ f, weightProjector J ℓ p = weightClass J ℓ f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  exact ⟨extractWeight K ℓ p, rfl⟩

/-- The chart monomials of positive tensor degree. -/
def PositiveChart (t : ι → ℤ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ iota t = r • iota lam

omit [Fintype ι] in
theorem positiveChart_lift : PositiveChart iota lam lam :=
  ⟨1, Nat.zero_lt_one, (one_smul ℕ _).symm⟩

variable [(extendedIdeal J).IsPrime]

/-- Compare a/p_d and b/p_s in their common fraction field, one weight at a time.
A compatible s lets us divide out p_s without picking up factors of hᵢ. -/
theorem divide_component (u d s : ι → ℤ) (a b : Q)
    (he : chartMonomial J s * a = chartMonomial J d * b)
    (hs : ∀ i, (0 ≤ (u - d) i ∧ 0 ≤ s i) ∨ ((u - d) i ≤ 0 ∧ s i ≤ 0)) :
    ∃ f, chartMonomial J d * weightClass J (u - d) f = weightProjector J u a := by
  obtain ⟨f, hf⟩ := exists_weightClass J (u - d + s) b
  refine ⟨f, chartMonomial_cancel J s ?_⟩
  have hsum : u - d + s + d = u + s := by rw [add_right_comm, sub_add_cancel]
  rw [mul_left_comm, ← weightClass_add_of_compatible J _ _ hs, ← hf,
    ← weightProjector_chartMonomial_mul, ← weightProjector_chartMonomial_mul,
    hsum, he]

/-- If a/p_d has character mν and is regular on every positive chart,
then a is divisible by p_d with quotient of character mν. -/
theorem extend_on_charts (m : ℕ) (d : ι → ℤ) (a : Q)
    (ha : a ∈ semiInvariant J iota (m • iota lam + iota d))
    (hreg : ∀ t, PositiveChart iota lam t →
      ∃ (k : ℕ) (b : Q), chartMonomial J (k • t) * a = chartMonomial J d * b) :
    ∃ c ∈ semiInvariant J iota (m • iota lam), chartMonomial J d * c = a := by
  let W := (semiInvariant J iota (m • iota lam)).map
    (LinearMap.mulLeft K (chartMonomial J d))
  suffices a ∈ W from this
  obtain ⟨support, hsum⟩ := exists_weight_sum J a
  rw [← hsum]
  apply Submodule.sum_mem
  intro u _
  by_cases hu : iota u = m • iota lam + iota d
  · have hℓ : iota (u - d) = m • iota lam := by
      rw [map_sub, hu, add_sub_cancel_right]
    obtain ⟨t, r, hr, ht, hsign⟩ := exists_compatible_chart iota lam (u - d) m hℓ
    obtain ⟨k, b, hb⟩ := hreg t ⟨r, hr, ht⟩
    obtain ⟨f, hf⟩ := divide_component J u d (k • t) a b hb
      (compatible_nsmul _ _ hsign k)
    exact ⟨_, hℓ ▸ weightClass_mem J iota (u - d) f, hf⟩
  · rw [weightProjector_mem J iota _ ha hu]
    exact W.zero_mem

end Cutting.Hypertoric

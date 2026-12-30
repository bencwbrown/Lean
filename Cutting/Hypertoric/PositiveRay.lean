module

public import Cutting.Hypertoric.Semistable
public import Cutting.Hypertoric.SectionAlgebra

/-!
# Restriction to the semistable locus (Part II, Proposition 5.1)

We prove the comparison on the quotient presentation. A regular section
on the open has a numerator on D(p_λ). Equivariance controls the numerator's
character. Clearing denominators on the remaining charts supplies the
divisibility conditions of `extend_on_charts`.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open AlgebraicGeometry PrimeSpectrum TopologicalSpace MvPolynomial Multiplicative

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J
local notation "U" => semistableOpen J iota lam
local notation "S" => Regular (semistableOpen J iota lam)
local notation "res" => restrictFibre J iota lam

variable (hsep : SeparatesWeights K Y)

include hsep in
theorem restrict_mem (m : ℕ) {a : Q}
    (ha : a ∈ semiInvariant J iota (m • iota lam)) :
    res a ∈ descentSections J iota lam m := by
  intro k
  rw [reducingPull_restrict, (mem_semiInvariant_iff J iota _ hsep a).mp ha k, map_smul]

variable [(extendedIdeal J).IsPrime]

theorem restrict_injective : Function.Injective (res) :=
  Regular.injective (chartMonomial_ne_zero J lam)
    (chart_le J iota lam (positiveChart_lift iota lam))

theorem clear_chart {t : ι → ℤ} (ht : PositiveChart iota lam t) (s : S) :
    ∃ (n : ℕ) (a : Q), res (chartMonomial J (n • t)) * s = res a := by
  obtain ⟨n, a, ha⟩ := Regular.clear (chartMonomial_ne_zero J t) (chart_le J iota lam ht) s
  refine ⟨n, a, ?_⟩
  rw [← chartMonomial_pow]
  exact ha

include hsep in
theorem numerator_mem (m : ℕ) {s : S} (hs : s ∈ descentSections J iota lam m)
    (d : ι → ℤ) (a : Q) (ha : res (chartMonomial J d) * s = res a) :
    a ∈ semiInvariant J iota (m • iota lam + iota d) := by
  apply (mem_semiInvariant_iff J iota _ hsep a).mpr
  intro k
  apply restrict_injective J iota lam
  rw [← reducingPull_restrict, map_smul, ← ha, map_mul, reducingPull_restrict,
    torusPull_chart, map_smul, hs k, smul_mul_assoc, mul_smul_comm, smul_comm,
    ofAdd_add, map_mul, Units.val_mul, mul_smul]

include hsep in
/-- Extension in every nonnegative degree. Injectivity gives uniqueness. -/
theorem extend_section (m : ℕ) {s : S} (hs : s ∈ descentSections J iota lam m) :
    ∃! a : Q, a ∈ semiInvariant J iota (m • iota lam) ∧ res a = s := by
  have hlam := positiveChart_lift iota lam
  obtain ⟨n, a, ha⟩ := clear_chart J iota lam hlam s
  have hw := numerator_mem J iota lam hsep m hs (n • lam) a ha
  have hreg : ∀ t, PositiveChart iota lam t →
      ∃ (k : ℕ) (b : Q), chartMonomial J (k • t) * a = chartMonomial J (n • lam) * b := by
    intro t ht
    obtain ⟨k, b, hb⟩ := clear_chart J iota lam ht s
    refine ⟨k, b, restrict_injective J iota lam ?_⟩
    rw [map_mul, map_mul, ← ha, ← hb, mul_left_comm]
  obtain ⟨c, hc, he⟩ := extend_on_charts J iota lam m (n • lam) a hw hreg
  have he' : res c = s := by
    apply Regular.cancel (chartMonomial_ne_zero J lam) (chart_le J iota lam hlam) n
    change res (chartMonomial J lam ^ n) * res c = res (chartMonomial J lam ^ n) * s
    rw [chartMonomial_pow, ← map_mul, he, ha]
  exact ⟨c, ⟨hc, he'⟩, fun b hb => restrict_injective J iota lam (hb.2.trans he'.symm)⟩

include hsep in
theorem restriction_image (m : ℕ) :
    (semiInvariant J iota (m • iota lam)).map (res).toLinearMap =
      descentSections J iota lam m := by
  ext s
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact restrict_mem J iota lam hsep m ha
  · intro hs
    obtain ⟨a, ⟨ha, he⟩, _⟩ := extend_section J iota lam hsep m hs
    exact ⟨a, ha, he⟩

/-- The degree-m comparison, given by restriction itself. -/
def restrictionEquiv (m : ℕ) :
    semiInvariant J iota (m • iota lam) ≃ₗ[K] descentSections J iota lam m :=
  (Submodule.equivMapOfInjective (res).toLinearMap (restrict_injective J iota lam) _).trans
    (LinearEquiv.ofEq _ _ (restriction_image J iota lam hsep m))

theorem restrictionEquiv_apply (m : ℕ) (a : semiInvariant J iota (m • iota lam)) :
    (restrictionEquiv J iota lam hsep m a).val = res a.val := rfl

/-- Multiplication is inherited from the coordinate ring. -/
theorem rayGrades (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y)
    (lam : ι → ℤ) (hsep : SeparatesWeights K Y) :
    SectionGrades (fun m : ℕ => semiInvariant J iota (m • iota lam)) where
  one_mem := by
    rw [mem_semiInvariant_iff J iota _ hsep]
    intro k
    simp
  mul_mem := by
    intro m n x y hx hy
    rw [add_smul]
    exact semiInvariant_mul J iota _ hsep hx hy

include hsep in
theorem descentGrades : SectionGrades (descentSections J iota lam) :=
  (rayGrades J iota lam hsep).of_map (res) (restriction_image J iota lam hsep)

/-- The direct sums are represented by polynomials with their m-th coefficient
in the m-th space, so even for the trivial character tensor degrees stay separate. -/
def gradedRestriction :
    sectionAlgebra _ (rayGrades J iota lam hsep) ≃ₐ[K]
      sectionAlgebra _ (descentGrades J iota lam hsep) :=
  sectionAlgebraEquiv _ _ (res) (restrict_injective J iota lam)
    (restriction_image J iota lam hsep)

theorem gradedRestriction_coeff (p : sectionAlgebra _ (rayGrades J iota lam hsep)) (m : ℕ) :
    (gradedRestriction J iota lam hsep p).val.coeff m = res (p.val.coeff m) :=
  sectionAlgebraEquiv_coeff _ _ _ _ _ p m

end Cutting.Hypertoric

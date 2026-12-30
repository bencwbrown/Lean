module

public import Cutting.Hypertoric.TorusCharacters

/-!
# Semi-invariants on algebra-valued points (Part II, Proposition 5.1)

The character identity must still hold after base change. Given two points
related by a torus element over an arbitrary commutative K-algebra, we first
check this identity on monomials and then pass to their linear span.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial Multiplicative

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (ν : Y)

variable {A : Type*} [CommRing A] [Algebra K A]
variable (x y : (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) →ₐ[K] A)
  (k : Multiplicative Y →* Aˣ)
variable (h : ∀ i : ι ⊕ ι, y (Ideal.Quotient.mk (extendedIdeal J) (X i)) =
    (k (ofAdd (iota (difference (Finsupp.single i 1)))) : A) *
      x (Ideal.Quotient.mk (extendedIdeal J) (X i)))

include h in
/-- Each monomial transforms by the character of its exponent difference. -/
theorem monomial_eval_of_torus (m : (ι ⊕ ι) →₀ ℕ) :
    y (Ideal.Quotient.mk (extendedIdeal J) (monomial m 1)) =
    (k (ofAdd (iota (difference m))) : A) *
      x (Ideal.Quotient.mk (extendedIdeal J) (monomial m 1)) := by
  induction m using Finsupp.induction₂ with
  | zero =>
    have hz : difference (0 : (ι ⊕ ι) →₀ ℕ) = 0 := by funext i; simp [difference]
    simp [hz]
  | add_single i n m _ hnz ih =>
    clear hnz
    induction n with
    | zero => simpa using ih
    | succ n hn =>
      have hm : monomial (m + Finsupp.single i n + Finsupp.single i 1) (1 : K) =
          monomial (m + Finsupp.single i n) 1 * X i := by
        rw [X, monomial_mul_monomial, mul_one]
      rw [Finsupp.single_add, ← add_assoc, hm, map_mul, map_mul, map_mul, hn, h i,
        difference_add _ (Finsupp.single i 1), map_add, ofAdd_add, map_mul, Units.val_mul]
      rw [mul_mul_mul_comm]

include h in
/-- A semi-invariant on the moment quotient satisfies the character identity
for every pair of torus-related A-points, even if A has nilpotents. -/
theorem semiInvariant_eval {a : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J}
    (ha : a ∈ semiInvariant J iota ν) :
    y a = (k (ofAdd ν) : A) * x a := by
  rw [semiInvariant_eq_span] at ha
  induction ha using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨m, hm, rfl⟩ := hm
    change iota (difference m) = ν at hm
    rw [monomial_eval_of_torus J iota x y k h, hm]
  | zero => rw [map_zero, map_zero, mul_zero]
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | smul _ _ _ ha => rw [map_smul, map_smul, ha, mul_smul_comm]

end Cutting.Hypertoric

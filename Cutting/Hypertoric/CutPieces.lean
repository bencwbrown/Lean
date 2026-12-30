module

public import Cutting.Hypertoric.CutMonomials
public import Cutting.Hypertoric.WeightDivision
public import Cutting.Hypertoric.PolynomialDivision

/-!
# Divisibility by chart monomials in Part II, Theorem 5.6(i)

Multiplication by a chart monomial shifts the auxiliary exponent and the
full torus weight. We can therefore test divisibility separately at every
pair of indices. For each pair a fixed denominator for all powers suffices.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial

variable {ι K : Type*} [Fintype ι] [Field K] (J : Ideal (MvPolynomial ι K))

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J

/-- The term of auxiliary degree j and full weight u. -/
def cutPiece (j : ℕ) (u : ι → ℤ) (p : (Q)[X]) : (Q)[X] :=
  monomial j (weightProjector J u (p.coeff j))

private theorem cutMono_eq_monomial_weightClass (b : CutExponent ι) :
    ∃ f, cutMono J b = monomial (b none) (weightClass J (difference (baseExp b)) f) := by
  obtain ⟨f, hf⟩ := exists_weightClass J (difference (baseExp b))
    (Ideal.Quotient.mk (extendedIdeal J) (MvPolynomial.monomial (baseExp b) 1))
  rw [weightProjector_monomial, ite_eq_left rfl] at hf
  exact ⟨f, by rw [cutMono, hf]⟩

theorem cutPiece_cutMono_mul (v : CutExponent ι) (j : ℕ) (u : ι → ℤ) (p : (Q)[X]) :
    cutPiece J (j + v none) (u + difference (baseExp v)) (cutMono J v * p) =
      cutMono J v * cutPiece J j u p := by
  obtain ⟨f, hf⟩ := cutMono_eq_monomial_weightClass J v
  rw [cutPiece, cutPiece, hf, coeff_monomial_mul, weightProjector_weightClass_mul,
    monomial_mul_monomial, add_comm j]

theorem cutMono_dvd_piece (b : CutExponent ι) (j : ℕ) (u : ι → ℤ) (p : (Q)[X])
    (h : cutMono J b ∣ p) : cutMono J b ∣ cutPiece J j u p := by
  obtain ⟨q, rfl⟩ := h
  by_cases hj : b none ≤ j
  · refine ⟨cutPiece J (j - b none) (u - difference (baseExp b)) q, ?_⟩
    rw [← cutPiece_cutMono_mul, Nat.sub_add_cancel hj, sub_add_cancel]
  · rw [cutPiece, cutMono, ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul', ite_eq_right hj, mul_zero, map_zero, map_zero]
    exact dvd_zero _

theorem cutMono_dvd_mul_piece (b v : CutExponent ι) (j : ℕ) (u : ι → ℤ) (p : (Q)[X])
    (h : cutMono J b ∣ cutMono J v * p) :
    cutMono J b ∣ cutMono J v * cutPiece J j u p := by
  rw [← cutPiece_cutMono_mul]
  exact cutMono_dvd_piece J b _ _ _ h

theorem cutMono_dvd_of_pieces (b : CutExponent ι) (p : (Q)[X])
    (h : ∀ j u, cutMono J b ∣ cutPiece J j u p) : cutMono J b ∣ p := by
  rw [as_sum_support p]
  refine Finset.dvd_sum fun j _ => ?_
  obtain ⟨s, hs⟩ := exists_weight_sum J (p.coeff j)
  rw [← hs, map_sum]
  exact Finset.dvd_sum fun u _ => h j u

variable {ρ : Type*} [Fintype ρ] {n : ℕ} {g : ρ → ι →₀ K}
  (hg : LinearIndependent K g) (hdim : Fintype.card ι = Fintype.card ρ + n)

local notation "I₀" => momentIdeal g

include hg hdim in
/-- If a single power of the denominator clears all powers of the fraction
on one piece, the quotient is polynomial in the auxiliary variable and
its coefficient belongs to the moment ring. -/
theorem cutMono_dvd_piece_of_powers [(extendedIdeal I₀).IsPrime] (b : CutExponent ι)
    (j : ℕ) (u : ι → ℤ) (p : (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal I₀)[X])
    (hb : cutMono I₀ b ≠ 0)
    (h : ∃ M : ℕ, ∀ k : ℕ, cutMono I₀ b ^ k ∣ cutMono I₀ b ^ M * cutPiece I₀ j u p ^ k) :
    cutMono I₀ b ∣ cutPiece I₀ j u p := by
  obtain ⟨r, hr⟩ := cutMono_eq_monomial_weightClass I₀ b
  obtain ⟨f, hf⟩ := exists_weightClass I₀ u (p.coeff j)
  rw [hr] at hb
  rw [hr, cutPiece, hf] at h ⊢
  have hr₀ := mt (monomial_eq_zero_iff _ _).mpr hb
  exact monomial_dvd_of_powers _ _ _ _ hr₀
    (weightClass_dvd_of_powers hg hdim u _ f r hr₀) h

end Cutting.Hypertoric

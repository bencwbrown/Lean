module

public import Cutting.Hypertoric.PositiveRay

/-!
# Evaluation on a semistable chart

For any K-algebra A, an A-point of the moment fibre for which p_t is a
unit factors through D(p_t). Restriction followed by the universal map
from the localization evaluates any regular section at that point.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open AlgebraicGeometry PrimeSpectrum TopologicalSpace MvPolynomial Multiplicative

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J
local notation "Oₛ" => Regular (semistableOpen J iota lam)
local notation "res" => restrictFibre J iota lam

variable {A : Type*} [CommRing A] [Algebra K A]

/-- Evaluation at x using the chart D(p_t). -/
def chartEval
    {t : ι → ℤ} (ht : PositiveChart iota lam t)
    (x : (Q) →ₐ[K] A) (hx : IsUnit (x (chartMonomial J t))) : Oₛ →ₐ[K] A where
  __ := (IsLocalization.Away.lift (S := Regular (basicOpen (chartMonomial J t)))
    (chartMonomial J t) (g := x.toRingHom) hx).comp
    (Regular.restrict (chart_le J iota lam ht))
  commutes' c := by
    change IsLocalization.Away.lift (chartMonomial J t) (g := x.toRingHom) hx
      (algebraMap Q (Regular (basicOpen (chartMonomial J t))) (algebraMap K Q c)) = _
    rw [IsLocalization.Away.lift_eq]
    exact x.commutes c

theorem chartEval_restrict
    {t : ι → ℤ} (ht : PositiveChart iota lam t)
    (x : (Q) →ₐ[K] A) (hx : IsUnit (x (chartMonomial J t))) (a : Q) :
    chartEval J iota lam ht x hx (res a) = x a :=
  IsLocalization.Away.lift_eq (S := Regular (basicOpen (chartMonomial J t)))
    (chartMonomial J t) (g := x.toRingHom) hx a

variable [(extendedIdeal J).IsPrime]

/-- The value is forced by x, independently of the chosen positive chart. -/
theorem chartEval_unique
    {t : ι → ℤ} (ht : PositiveChart iota lam t)
    (x : (Q) →ₐ[K] A) (hx : IsUnit (x (chartMonomial J t)))
    (φ : Oₛ →ₐ[K] A) (hφ : ∀ a, φ (res a) = x a) (s : Oₛ) :
    chartEval J iota lam ht x hx s = φ s := by
  obtain ⟨n, a, ha⟩ := clear_chart J iota lam ht s
  rw [← chartMonomial_pow] at ha
  apply (hx.pow n).mul_left_cancel
  have h₁ := congrArg (chartEval J iota lam ht x hx) ha
  have h₂ := congrArg φ ha
  rw [map_mul, chartEval_restrict, chartEval_restrict, map_pow] at h₁
  rw [map_mul, hφ, hφ, map_pow] at h₂
  exact h₁.trans h₂.symm

omit [(extendedIdeal J).IsPrime] in
/-- Pullback on each z or w coordinate, with the sign determined by the summand. -/
theorem torusPull_X (k : Multiplicative Y →* Kˣ) (i : ι ⊕ ι) :
    torusPull J iota k (Ideal.Quotient.mk (extendedIdeal J) (X i)) =
      (k (ofAdd (iota (difference (Finsupp.single i 1)))) : K) •
        Ideal.Quotient.mk (extendedIdeal J) (X i) := by
  rw [torusPull_mk, X, polynomialPull_monomial]
  exact map_smul (Ideal.Quotient.mkₐ K (extendedIdeal J)) _ _

end Cutting.Hypertoric

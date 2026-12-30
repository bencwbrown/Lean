module

public import Cutting.Degeneration.InducedKahler
public import Cutting.Degeneration.MetricDual
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The gradient–Hamiltonian field of the parameter

The differential of Re τ in the chart is constant. Its metric dual
depends on the point through the pullback metric. Normalising the
negative gradient makes τ decrease at unit speed. We keep the sign
of the contraction explicit, with ω(u,v) = G(iu,v).
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {b : Model ι κ}

/-- The two parameter functions are linear in the chosen holomorphic coordinates. -/
def realParameter (ι κ : Type*) [Fintype ι] [Fintype κ] : Model ι κ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.fst ℝ _ _)

def imagParameter (ι κ : Type*) [Fintype ι] [Fintype κ] : Model ι κ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ _ _)

/-- Gradient of Re τ for the induced metric. -/
def gradRe (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (b : Model ι κ) : Model ι κ :=
  metricDual (inducedMetric L ℓ b) (realParameter ι κ)

def gradSq (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (b : Model ι κ) : ℝ :=
  inducedMetric L ℓ b (gradRe L ℓ b) (gradRe L ℓ b)

/-- The coefficient of d Im τ in the contraction with the two-form. -/
def fieldFactor (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (b : Model ι κ) : ℝ :=
  -(gradSq L ℓ b)⁻¹

/-- The downward gradient–Hamiltonian vector field, in the chart. -/
def gradientHamiltonian (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (b : Model ι κ) : Model ι κ :=
  fieldFactor L ℓ b • gradRe L ℓ b

theorem gradRe_pair (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (u : Model ι κ) :
    inducedMetric L ℓ b (gradRe L ℓ b) u = u.1.re :=
  metricDual_spec (inducedMetric_pos hL ℓ hb) (realParameter ι κ) u

theorem gradRe_unique (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) {v : Model ι κ}
    (hv : ∀ u, inducedMetric L ℓ b v u = u.1.re) : v = gradRe L ℓ b :=
  metricDual_unique (inducedMetric_pos hL ℓ hb) (η := realParameter ι κ) hv

theorem gradRe_smooth (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : ContDiffAt ℝ ∞ (gradRe L ℓ) b :=
  metricDual_smooth (inducedMetric_smooth L ℓ hb) (inducedMetric_pos hL ℓ hb) (realParameter ι κ)

theorem gradRe_ne_zero (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : gradRe L ℓ b ≠ 0 := by
  intro h
  have he := gradRe_pair hL ℓ hb (1, 0)
  simp [h] at he

theorem gradSq_pos (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : 0 < gradSq L ℓ b :=
  inducedMetric_pos hL ℓ hb _ (gradRe_ne_zero hL ℓ hb)

theorem gradSq_smooth (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : ContDiffAt ℝ ∞ (gradSq L ℓ) b := by
  have hg := gradRe_smooth hL ℓ hb
  exact ((inducedMetric_smooth L ℓ hb).clm_apply hg).clm_apply hg

theorem fieldFactor_smooth (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : ContDiffAt ℝ ∞ (fieldFactor L ℓ) b :=
  ((gradSq_smooth hL ℓ hb).inv (gradSq_pos hL ℓ hb).ne').neg

theorem gradientHamiltonian_smooth (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : ContDiffAt ℝ ∞ (gradientHamiltonian L ℓ) b :=
  (fieldFactor_smooth hL ℓ hb).smul (gradRe_smooth hL ℓ hb)

/-- The complex structure exchanges the two parameter differentials. -/
theorem gradRe_form (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (u : Model ι κ) :
    inducedForm L ℓ b ![gradRe L ℓ b, u] = u.1.im := by
  rw [inducedForm_eq_neg_metric L ℓ hb, gradRe_pair hL ℓ hb, Prod.smul_fst, smul_eq_mul,
    Complex.I_mul_re, neg_neg]

theorem gradRe_im (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : (gradRe L ℓ b).1.im = 0 := by
  rw [← gradRe_form hL ℓ hb]
  exact (inducedForm L ℓ b).map_eq_zero_of_eq (i := 0) (j := 1) _ rfl (by decide)

/-- Simultaneously d Re τ(V) = -1 and d Im τ(V) = 0. -/
theorem gradientHamiltonian_parameter (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : (gradientHamiltonian L ℓ b).1 = -1 := by
  have hr : (gradRe L ℓ b).1.re = gradSq L ℓ b := (gradRe_pair hL ℓ hb _).symm
  rw [gradientHamiltonian, Prod.smul_fst]
  apply Complex.ext
  · rw [Complex.smul_re, smul_eq_mul, hr, fieldFactor, neg_mul,
      inv_mul_cancel₀ (gradSq_pos hL ℓ hb).ne', Complex.neg_re, Complex.one_re]
  · rw [Complex.smul_im, gradRe_im hL ℓ hb, smul_zero, Complex.neg_im, Complex.one_im, neg_zero]

theorem gradientHamiltonian_metric (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (u : Model ι κ) :
    inducedMetric L ℓ b (gradientHamiltonian L ℓ b) u = fieldFactor L ℓ b * u.1.re := by
  rw [gradientHamiltonian, map_smul]
  exact congrArg (fieldFactor L ℓ b * ·) (gradRe_pair hL ℓ hb u)

/-- The sign follows from the convention ω(u,v) = G(iu,v). -/
theorem gradientHamiltonian_form (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (u : Model ι κ) :
    inducedForm L ℓ b ![gradientHamiltonian L ℓ b,u] = fieldFactor L ℓ b * u.1.im := by
  rw [inducedForm_eq_neg_metric L ℓ hb, gradientHamiltonian_metric hL ℓ hb,
    Prod.smul_fst, smul_eq_mul, Complex.I_mul_re, mul_neg, neg_neg]

theorem gradientHamiltonian_length (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) :
    inducedMetric L ℓ b (gradientHamiltonian L ℓ b) (gradientHamiltonian L ℓ b) =
      (gradSq L ℓ b)⁻¹ := by
  rw [gradientHamiltonian_metric hL ℓ hb, gradientHamiltonian_parameter hL ℓ hb, fieldFactor,
    Complex.neg_re, Complex.one_re, neg_mul_neg, mul_one]

/-- Differential identities in terms of the actual Fréchet derivatives. -/
theorem gradientHamiltonian_identities (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) :
    let V := gradientHamiltonian L ℓ b
    fderiv ℝ (realParameter ι κ) b V = -1 ∧ fderiv ℝ (imagParameter ι κ) b V = 0 ∧
      ∀ u, inducedForm L ℓ b ![V,u] = fieldFactor L ℓ b * fderiv ℝ (imagParameter ι κ) b u := by
  dsimp only
  rw [(realParameter ι κ).hasFDerivAt.fderiv, (imagParameter ι κ).hasFDerivAt.fderiv]
  refine ⟨?_, ?_, gradientHamiltonian_form hL ℓ hb⟩
  · change (gradientHamiltonian L ℓ b).1.re = -1
    rw [gradientHamiltonian_parameter hL ℓ hb, Complex.neg_re, Complex.one_re]
  · change (gradientHamiltonian L ℓ b).1.im = 0
    rw [gradientHamiltonian_parameter hL ℓ hb, Complex.neg_im, Complex.one_im, neg_zero]

end Cutting.Degeneration.Transport

module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# A Cartesian Jacobian for a radial change of scale

The scale depends on the squared radius. Computing directly in Cartesian
coordinates gives one formula for the whole plane, including the centre.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open scoped ContDiff

/-- Oriented area in the real basis (1, I). -/
def planeDet (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

theorem planeDet_mul (z u v : ℂ) :
    planeDet (z * u) (z * v) = Complex.normSq z * planeDet u v := by
  simp only [planeDet, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem normSq_contDiff : ContDiff ℝ ∞ Complex.normSq := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  exact (hr.mul hr).add (hi.mul hi)

/-- The scaling function takes the squared modulus as its argument. -/
def radialDilation (a : ℝ → ℝ) (q : ℂ) : ℂ := q * (a (Complex.normSq q) : ℂ)

theorem radialDilation_contDiff (a : ℝ → ℝ) (ha : ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ a t) :
    ContDiff ℝ ∞ (radialDilation a) := by
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  have hd := (ha _ (Complex.normSq_nonneg q)).comp q normSq_contDiff.contDiffAt
  exact contDiffAt_id.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q hd)

theorem radialDilation_fderiv (a : ℝ → ℝ) (q u : ℂ)
    (ha : DifferentiableAt ℝ a (Complex.normSq q)) :
    fderiv ℝ (radialDilation a) q u =
      q * (↑(deriv a (Complex.normSq q) * (2 * (q.re * u.re + q.im * u.im))) : ℂ) +
        (a (Complex.normSq q) : ℂ) * u := by
  have hr : HasFDerivAt Complex.re Complex.reCLM q := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt Complex.im Complex.imCLM q := Complex.imCLM.hasFDerivAt
  have hn := (hr.mul hr).add (hi.mul hi)
  have hd := ha.hasDerivAt.comp_hasFDerivAt (f := Complex.normSq) q hn
  have hf := (hasFDerivAt_id q).mul (Complex.ofRealCLM.hasFDerivAt.comp q hd)
  change fderiv ℝ (id * (Complex.ofRealCLM ∘ (a ∘ Complex.normSq))) q u = _
  rw [hf.fderiv]
  change q * (↑(deriv a (Complex.normSq q) *
    (q.re * u.re + q.re * u.re + (q.im * u.im + q.im * u.im))) : ℂ) +
    (a (Complex.normSq q) : ℂ) * u = _
  rw [show q.re * u.re + q.re * u.re + (q.im * u.im + q.im * u.im) =
    2 * (q.re * u.re + q.im * u.im) by ring]

theorem radialDilation_fderiv_zero (a : ℝ → ℝ) (u : ℂ) (ha : DifferentiableAt ℝ a 0) :
    fderiv ℝ (radialDilation a) 0 u = (a 0 : ℂ) * u := by
  rw [radialDilation_fderiv a 0 u (by simpa using ha)]
  simp

/-- The Jacobian factor is the derivative of t ⋅ a(t)² with respect to t. -/
theorem radialDilation_det (a : ℝ → ℝ) (q u v : ℂ)
    (ha : DifferentiableAt ℝ a (Complex.normSq q)) :
    planeDet (fderiv ℝ (radialDilation a) q u) (fderiv ℝ (radialDilation a) q v) =
      (a (Complex.normSq q)^2 + 2 * Complex.normSq q * a (Complex.normSq q) *
        deriv a (Complex.normSq q)) * planeDet u v := by
  rw [radialDilation_fderiv a q u ha, radialDilation_fderiv a q v ha]
  simp only [planeDet, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero, sub_zero,
    Complex.normSq_apply]
  ring

end Cutting.Degeneration

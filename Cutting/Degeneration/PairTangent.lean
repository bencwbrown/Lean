module

public import Cutting.Degeneration.RadialDensity
public import Cutting.Degeneration.RadialJacobian
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp

/-!
# The two-form induced by one central pair

A tangent vector satisfies the linearisation of the real moment
equation and the product equation. These two conditions determine
the alternating pairing of any two lifts. The calculation works at
a zero of either coordinate, with no choice of phase.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration

def planeDot (z u : ℂ) : ℝ := z.re * u.re + z.im * u.im

theorem coordMoment_contDiff : ContDiff ℝ ∞ coordMoment :=
  normSq_contDiff.div_const 2

theorem coordMoment_fderiv (z u : ℂ) : fderiv ℝ coordMoment z u = planeDot z u := by
  have hr : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h := ((hr.mul hr).add (hi.mul hi)).const_mul (2 : ℝ)⁻¹
  have he : coordMoment = fun q => (2 : ℝ)⁻¹ *
      (Complex.re * Complex.re + Complex.im * Complex.im) q := by
    funext q
    rw [coordMoment, div_eq_inv_mul]
    rfl
  rw [he, h.fderiv]
  change (2 : ℝ)⁻¹ * (z.re * u.re + z.re * u.re + (z.im * u.im + z.im * u.im)) = _
  unfold planeDot
  ring

/-- A lift (a,b) of u at fixed residual moment. -/
def PairTangent (z w c u a b : ℂ) : Prop :=
  planeDot z a = planeDot w b ∧ w * a + z * b = c * u

/-- Every differentiable choice of representatives gives such lifts. -/
theorem pairTangent_of_section {z w : ℂ → ℂ} {l : ℝ} {c q : ℂ}
    (hz : DifferentiableAt ℝ z q) (hw : DifferentiableAt ℝ w q)
    (hm : ∀ x, coordMoment (z x) - coordMoment (w x) = l)
    (hp : ∀ x, z x * w x = c * x) (u : ℂ) :
    PairTangent (z q) (w q) c u (fderiv ℝ z q u) (fderiv ℝ w q u) := by
  have hd := coordMoment_contDiff.differentiable (by simp)
  have h := ((hd (z q)).hasFDerivAt.comp q hz.hasFDerivAt).sub
    ((hd (w q)).hasFDerivAt.comp q hw.hasFDerivAt)
  have e : coordMoment ∘ z - coordMoment ∘ w = fun _ => l := funext hm
  have h' := h.fderiv
  rw [e, fderiv_const_apply] at h'
  have eq := congrArg (fun a : ℂ →L[ℝ] ℝ => a u) h'
  change 0 = fderiv ℝ coordMoment (z q) (fderiv ℝ z q u) -
    fderiv ℝ coordMoment (w q) (fderiv ℝ w q u) at eq
  rw [coordMoment_fderiv, coordMoment_fderiv] at eq
  refine ⟨sub_eq_zero.mp eq.symm, ?_⟩
  have e' : z * w = fun x => c * id x := funext hp
  have he := (hz.hasFDerivAt.mul hw.hasFDerivAt).fderiv
  rw [e', ((hasFDerivAt_id (𝕜 := ℝ) q).const_mul c).fderiv] at he
  rw [add_comm]
  exact (congrArg (fun a : ℂ →L[ℝ] ℂ => a u) he).symm

/-- The cross terms of the product differential vanish on the fixed
moment level after subtracting the indicated multiple of the pair area. -/
private theorem pair_det_identity {z w a b e f : ℂ} (hu : planeDot z a = planeDot w b)
    (hv : planeDot z e = planeDot w f) :
    planeDet (w * a + z * b) (w * e + z * f) =
      (Complex.normSq z + Complex.normSq w) * (planeDet a e + planeDet b f) := by
  have h :
      planeDet (w * a + z * b) (w * e + z * f) -
        (Complex.normSq z + Complex.normSq w) * (planeDet a e + planeDet b f) =
      (planeDot z a - planeDot w b) * (planeDet w f - planeDet z e) +
      (planeDot z e - planeDot w f) * (planeDet z a - planeDet w b) := by
    simp only [planeDot, planeDet, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
    ring
  rw [hu, hv, sub_self, sub_self, zero_mul, zero_mul, add_zero] at h
  exact sub_eq_zero.mp h

theorem pair_normSq_sum {z w c q : ℂ} {l : ℝ}
    (hm : coordMoment z - coordMoment w = l) (hp : z * w = c * q) :
    Complex.normSq z + Complex.normSq w =
      2 * Real.sqrt (l ^ 2 + Complex.normSq c * Complex.normSq q) := by
  have h : l ^ 2 + Complex.normSq c * Complex.normSq q =
      ((Complex.normSq z + Complex.normSq w) / 2) ^ 2 := by
    rw [← hm, ← Complex.normSq_mul, ← hp, Complex.normSq_mul, coordMoment, coordMoment]
    ring
  rw [h, Real.sqrt_sq (div_nonneg (add_nonneg
    (Complex.normSq_nonneg z) (Complex.normSq_nonneg w)) zero_le_two)]
  ring

/-- The sum of the two ambient determinants is independent of the
lifts. The denominator stays positive throughout the regular level. -/
theorem pair_det_reduction {z w c q u v a b e f : ℂ} {l : ℝ} (hl : l ≠ 0)
    (hm : coordMoment z - coordMoment w = l) (hp : z * w = c * q)
    (hu : PairTangent z w c u a b) (hv : PairTangent z w c v e f) :
    planeDet a e + planeDet b f =
      2 * pairDensity l c (Complex.normSq q) * planeDet u v := by
  have h := pair_det_identity hu.1 hv.1
  rw [hu.2, hv.2, planeDet_mul, pair_normSq_sum hm hp] at h
  have hs := (Real.sqrt_pos.mpr (radialArgument_pos hl c (Complex.normSq_nonneg q))).ne'
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs)
  rw [← h, pairDensity]
  field_simp
  ring

end Cutting.Degeneration

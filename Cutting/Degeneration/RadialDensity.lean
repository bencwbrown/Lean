module

public import Cutting.Degeneration.Radial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# The area derivative in Remark 3.2

The independent variable t is the squared modulus. In the period-one
convention B'(t)/π will be the density relative to Cartesian area.
We differentiate the rationalised identity on [0,∞), so its endpoint
is included without taking the derivative of an angle.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration

theorem radialSqrt_eq_sqrt (x : ℝ) : radialSqrt x = Real.sqrt x := by
  apply (sq_eq_sq₀ (radialSqrt_nonneg _) (Real.sqrt_nonneg _)).mp
  exact (nonneg_root_exists (le_max_left 0 x)).choose_spec.2.trans
    ((max_comm _ _).trans Real.sq_sqrt'.symm)

theorem radialArgument_pos {l : ℝ} (hl : l ≠ 0) (c : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    0 < l ^ 2 + Complex.normSq c * t :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hl)
    (mul_nonneg (Complex.normSq_nonneg _) ht)

/-- Derivative in the squared radius of the moment of one pair. -/
def pairDensity (l : ℝ) (c : ℂ) (t : ℝ) : ℝ :=
  Complex.normSq c / (4 * Real.sqrt (l ^ 2 + Complex.normSq c * t))

theorem pairMoment_hasDerivAt {l : ℝ} (hl : l ≠ 0) (c : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (pairMoment l c) (pairDensity l c t) t := by
  have h : HasDerivAt (fun s : ℝ => l ^ 2 + Complex.normSq c * s) (Complex.normSq c) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul (Complex.normSq c)).const_add (l ^ 2))
  have he := ((h.sqrt (radialArgument_pos hl c ht).ne').sub_const l).div_const 2
  unfold pairMoment pairDensity
  simp only [radialSqrt_eq_sqrt]
  rw [div_div] at he
  convert he using 1
  ring

variable {ι : Type*} [Fintype ι] {ℓ : ι → ℝ} {c : ι → ℂ} {t : ℝ}

/-- B'(t), before dividing by π to obtain the Cartesian density. -/
def areaDerivative (ℓ : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℝ :=
  ∑ i, pairDensity (ℓ i) (c i) t

theorem discArea_hasDerivAt (hl : ∀ i, ℓ i ≠ 0) (c : ι → ℂ) (ht : 0 ≤ t) :
    HasDerivAt (discArea ℓ c) (areaDerivative ℓ c t) t := by
  have h : HasDerivAt (centralMoment ℓ c) (areaDerivative ℓ c t) t :=
    HasDerivAt.fun_sum (u := Finset.univ) (A := fun i => pairMoment (ℓ i) (c i))
      (fun i _ => pairMoment_hasDerivAt (hl i) (c i) ht)
  exact h.sub_const _

theorem areaDerivative_contDiffAt (hl : ∀ i, ℓ i ≠ 0) (c : ι → ℂ) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (areaDerivative ℓ c) t := by
  unfold areaDerivative pairDensity
  apply ContDiffAt.sum
  intro i _
  have hp := radialArgument_pos (hl i) (c i) ht
  exact contDiffAt_const.div (contDiffAt_const.mul
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).sqrt hp.ne'))
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr hp)).ne'

/-- The smooth extension of the scale factor in the draft. -/
def radialScale (ℓ : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℝ :=
  radialSqrt (radialScaleSq ℓ c t)

variable [Nonempty ι]

theorem areaDerivative_pos (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0) (ht : 0 ≤ t) :
    0 < areaDerivative ℓ c t :=
  Finset.sum_pos (fun i _ => div_pos (Complex.normSq_pos.mpr (hc i))
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr (radialArgument_pos (hl i) (c i) ht))))
    Finset.univ_nonempty

theorem radialScale_pos (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0) (t : ℝ) :
    0 < radialScale ℓ c t := by
  rw [radialScale, radialSqrt_eq_sqrt]
  exact Real.sqrt_pos.mpr (radialScaleSq_pos hl hc _)

theorem radialScale_contDiffAt (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (radialScale ℓ c) t := by
  unfold radialScale
  simp only [radialSqrt_eq_sqrt]
  refine ContDiffAt.sqrt ?_ (radialScaleSq_pos hl hc t).ne'
  unfold radialScaleSq
  simp only [radialSqrt_eq_sqrt]
  apply ContDiffAt.sum
  intro i _
  have hp := radialArgument_pos (hl i) (c i) ht
  exact contDiffAt_const.div
    (((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).sqrt hp.ne').add
    contDiffAt_const) (add_pos (Real.sqrt_pos.mpr hp) (abs_pos.mpr (hl i))).ne'

/-- The determinant of a radial rescaling is twice the derivative of
the area. Uniqueness of derivatives on the closed half-line includes t = 0. -/
theorem radialScale_deriv_identity (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0) (ht : 0 ≤ t) :
    radialScale ℓ c t ^ 2 + 2 * t * radialScale ℓ c t * deriv (radialScale ℓ c) t =
      2 * areaDerivative ℓ c t := by
  let a := radialScale ℓ c
  have ha : DifferentiableAt ℝ a t := (radialScale_contDiffAt hl hc ht).differentiableAt
    (by simp)
  have h := (ha.hasDerivAt.pow 2).mul (hasDerivAt_id' t)
  have eqn (s : ℝ) (hs : 0 ≤ s) : (a ^ 2) s * s = 2 * discArea ℓ c s := by
    change radialSqrt (radialScaleSq ℓ c s) ^ 2 * s = _
    rw [radialSqrt_sq (radialScaleSq_pos hl hc s).le, radialScaleSq_mul c hl hs]
  have h' : HasDerivWithinAt (a ^ 2 * fun s => s) (2 * areaDerivative ℓ c t)
      (Set.Ici 0) t :=
    (((discArea_hasDerivAt hl c ht).const_mul 2).hasDerivWithinAt).congr eqn (eqn t ht)
  rw [← h'.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  simp only [a, Pi.pow_apply]
  ring

end Cutting.Degeneration

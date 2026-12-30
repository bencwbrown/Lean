module

public import Cutting.Degeneration.FamilyField
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith

/-!
# Speed in the ambient metric

The period-one metric is Euclidean length squared divided by 2π.
We integrate speed in this metric and compare it with the product
norm only when estimating distance in the ambient complete space.
The normalisation identities are algebraic. They require no extension
of the geometric gradient to singular points.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def flatSpeed (v : Ambient ι κ) : ℝ := Real.sqrt (flatMetric ι κ v v)

theorem flatSpeed_continuous : Continuous (flatSpeed (ι := ι) (κ := κ)) :=
  ((flatMetric ι κ).continuous.clm_apply continuous_id).sqrt

theorem flatSpeed_nonneg (v : Ambient ι κ) : 0 ≤ flatSpeed v := Real.sqrt_nonneg _

theorem flatSpeed_neg (v : Ambient ι κ) : flatSpeed (-v) = flatSpeed v := by
  simp [flatSpeed]

theorem ambientLength_eq_flatSpeed (v : Ambient ι κ) :
    ambientLength v = Real.sqrt (2 * Real.pi) * flatSpeed v := by
  have hp := mul_pos zero_lt_two Real.pi_pos
  rw [flatSpeed, flatMetric_self, ← Real.sqrt_mul hp.le, mul_div_cancel₀ _ hp.ne',
    Real.sqrt_sq (show 0 ≤ ambientLength v from Real.sqrt_nonneg _)]

private theorem norm_pi_le_root {α : Type*} [Fintype α] (f : α → ℂ) :
    ‖f‖ ≤ Real.sqrt (∑ i, Complex.normSq (f i)) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  have he := Finset.single_le_sum (f := fun j => Complex.normSq (f j))
    (fun j _ => Complex.normSq_nonneg (f j)) (Finset.mem_univ i)
  simpa only [← Complex.sq_norm (f i), Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt he

theorem norm_le_ambientLength (v : Ambient ι κ) : ‖v‖ ≤ ambientLength v := by
  have hτ := Complex.normSq_nonneg v.1
  have hz : 0 ≤ ∑ i, Complex.normSq (v.2.1 i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hw : 0 ≤ ∑ i, Complex.normSq (v.2.2.1 i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hU : 0 ≤ ∑ j, Complex.normSq (v.2.2.2.1 j) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hy := Complex.normSq_nonneg v.2.2.2.2
  have he (z : ℂ) : ‖z‖ = Real.sqrt (Complex.normSq z) := by
    rw [← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
  simp only [Prod.norm_def, max_le_iff, ambientLength]
  refine ⟨?_, (norm_pi_le_root _).trans ?_, (norm_pi_le_root _).trans ?_,
    (norm_pi_le_root _).trans ?_, ?_⟩
  · rw [he]
    exact Real.sqrt_le_sqrt (by linarith only [hz, hw, hU, hy])
  · exact Real.sqrt_le_sqrt (by linarith only [hτ, hw, hU, hy])
  · exact Real.sqrt_le_sqrt (by linarith only [hτ, hz, hU, hy])
  · exact Real.sqrt_le_sqrt (by linarith only [hτ, hz, hw, hy])
  · rw [he]
    exact Real.sqrt_le_sqrt (by linarith only [hτ, hz, hw, hU])

theorem norm_le_flatSpeed (v : Ambient ι κ) :
    ‖v‖ ≤ Real.sqrt (2 * Real.pi) * flatSpeed v :=
  (norm_le_ambientLength v).trans_eq (ambientLength_eq_flatSpeed v)

theorem flatSpeed_normalized (v : Ambient ι κ) :
    flatSpeed ((-(flatMetric ι κ v v)⁻¹) • v) = 1 / flatSpeed v := by
  rw [flatSpeed, flatSpeed, one_div, ← Real.sqrt_inv]
  apply congrArg Real.sqrt
  simp only [map_smul, smul_apply, smul_eq_mul, neg_mul, mul_neg, neg_neg]
  by_cases h : flatMetric ι κ v v = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h, mul_one]

theorem flatSpeed_le_of_length {v : Ambient ι κ} {G p : ℝ} (hv : flatMetric ι κ v v = G⁻¹)
    (hp : 0 < p) (hG : p ≤ Real.sqrt G) : flatSpeed v ≤ 1 / p := by
  rw [flatSpeed, hv, Real.sqrt_inv, ← one_div]
  exact one_div_le_one_div_of_le hp hG

theorem flatSpeed_familyField (L : Axis κ →L[ℂ] (ι → ℂ)) (a : Ambient ι κ) :
    flatSpeed (familyField L a) = 1 / Real.sqrt (familyGradSq L a) :=
  flatSpeed_normalized (familyGradient L a)

theorem flatSpeed_familyField_le {L : Axis κ →L[ℂ] (ι → ℂ)} {a : Ambient ι κ} {p : ℝ}
    (hp : 0 < p) (hg : p ≤ Real.sqrt (familyGradSq L a)) :
    flatSpeed (familyField L a) ≤ 1 / p := by
  rw [flatSpeed_familyField]
  exact one_div_le_one_div_of_le hp hg

end Cutting.Degeneration.Transport

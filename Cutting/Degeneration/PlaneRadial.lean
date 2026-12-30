module

public import Cutting.Degeneration.RadialProduct
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The centre of the T*ℙ² example

At the barycentre the three moment differences equal 1/3. The chosen
axis has coefficients (1,1,-2). The entire outer edge of the moment
triangle has q = 0, where the differential is multiplication by 3.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.ProjectivePlane

open Cutting.Hypertoric

def barycentreLevel : Fin 3 → ℝ := fun _ => 1 / 3

def axisCoefficients : Fin 3 → ℂ := ![1, 1, -2]

theorem barycentre_regular : RegularLevel barycentreLevel 1 := by
  constructor
  · norm_num [realSlack, barycentreLevel, Fin.sum_univ_succ]
  · intro i
    norm_num [barycentreLevel]

theorem axisCoefficients_nonzero (i : Fin 3) : axisCoefficients i ≠ 0 := by
  fin_cases i <;> norm_num [axisCoefficients]

/-- This is the differential at every point with q = 0, including
the two endpoints of the edge h + k₂ = 1. -/
theorem barycentre_fderiv (u : ℂ) :
    fderiv ℝ (radialMap barycentreLevel axisCoefficients) 0 u = 3 * u := by
  rw [radialMap_fderiv_zero barycentre_regular.2 axisCoefficients_nonzero]
  have h : (∑ i, Complex.normSq (axisCoefficients i) / (2 * |barycentreLevel i|)) =
      (3 : ℝ) ^ 2 := by
    norm_num [Fin.sum_univ_succ, axisCoefficients, barycentreLevel, Complex.normSq_apply]
  rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- The form is regular on this edge, with density nine times the
standard one in the original coordinate. -/
theorem barycentre_form_zero (v : Fin 2 → ℂ) :
    centralPairForm barycentreLevel axisCoefficients 0 v = 9 * standardForm 0 v := by
  rw [← radialMap_pullback_pairs barycentre_regular.2 axisCoefficients_nonzero]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    standardForm_apply, standardForm_apply, Function.comp_apply, Function.comp_apply,
    barycentre_fderiv, barycentre_fderiv, planeDet_mul]
  have h : Complex.normSq 3 = 9 := by norm_num [Complex.normSq_apply]
  rw [h]
  ring

/-- The level-one equation with h + k₂ = 1 forces the centre, and
conversely. This argument makes no assumption on the two phases. -/
theorem barycentre_edge (q y U : ℂ)
    (h : centralMoment barycentreLevel axisCoefficients (Complex.normSq q) +
      coordMoment y + coordMoment U = 1) :
    coordMoment y + coordMoment U = 1 ↔ q = 0 := by
  have h0 : centralMoment barycentreLevel axisCoefficients 0 = 0 := by
    rw [centralMoment_zero]
    norm_num [realSlack, barycentreLevel, Fin.sum_univ_succ]
  constructor
  · intro he
    have hq := (centralMoment_strictMono barycentreLevel axisCoefficients_nonzero).injOn
      (Complex.normSq_nonneg q) (Set.mem_Ici.mpr le_rfl) (by linarith)
    exact Complex.normSq_eq_zero.mp hq
  · rintro rfl
    simpa only [map_zero, h0, zero_add] using h

end Cutting.Degeneration.ProjectivePlane

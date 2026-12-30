module

public import Cutting.Degeneration.CentralReduction
public import Cutting.Degeneration.FSLine
public import Cutting.Degeneration.PlaneRadial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The scale on a projective line and two regular projective planes -/

@[expose] public noncomputable section

open MeasureTheory
namespace Cutting.Degeneration

open Cutting.Hypertoric Hopf

/-- The homogeneous calculation of the density agrees with the form
on the actual affine atlas in complex dimension one. -/
theorem Hopf.fsChart_lineDensity (w : ℂ) :
    fsChart (none : Option Unit) (fun _ => w) ![fun _ => 1, fun _ => Complex.I] =
      lineDensity w := by
  rw [fsChart_apply, chartLift_fderiv, chartLift_fderiv]
  rfl

/-- In dimension one the integral on the affine chart of the reduced
form calculated from a section of the original level is d minus the slack. -/
theorem Hopf.centralLine_area {ι : Type*} [Fintype ι] [Nonempty ι]
    {ℓ : ι → ℝ} {c : ι → ℂ} {d : ℝ} (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0) :
    let L := fun w : Unit → ℂ => (centralLift h hc none w).val
    (∫ z : ℂ, ((productPlaneForm Unit (centralPairForm ℓ c) (L (fun _ => z))).compContinuousLinearMap
      (fderiv ℝ L (fun _ => z))) ![fun _ => 1, fun _ => Complex.I]) = d - realSlack ℓ := by
  dsimp only
  refine Eq.trans ?_ (lineArea_scaled _)
  apply integral_congr_ae
  filter_upwards with z
  rw [centralLift_pullback, ← fsChart_lineDensity]
  rfl

namespace ProjectivePlane

/-- For the barycentre of the triangle the full reduction has scale one. -/
theorem barycentre_reduction :
    IsProjectiveReduction (Fin 2) barycentre_regular axisCoefficients_nonzero 1 := by
  have e := centralReduction (Fin 2) barycentre_regular axisCoefficients_nonzero
  have hs : realSlack barycentreLevel = 0 := by
    norm_num [realSlack, barycentreLevel, Fin.sum_univ_succ]
  rwa [hs, sub_zero] at e

/-- At x = (-1/3, 1/3) the first factor changes sign and contributes slack. -/
def outerLevel : Fin 3 → ℝ := ![-1 / 3, 1 / 3, 1]

theorem outer_slack : realSlack outerLevel = 1 / 3 := by
  norm_num [realSlack, outerLevel, Fin.sum_univ_succ]

theorem outer_regular : RegularLevel outerLevel 1 := by
  constructor
  · rw [outer_slack]
    norm_num
  · intro i
    fin_cases i <;> norm_num [outerLevel]

/-- Moving to this outer chamber changes the scale to two thirds. -/
theorem outer_reduction :
    IsProjectiveReduction (Fin 2) outer_regular axisCoefficients_nonzero (2 / 3) := by
  have e := centralReduction (Fin 2) outer_regular axisCoefficients_nonzero
  rwa [outer_slack, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at e

end ProjectivePlane
end Cutting.Degeneration

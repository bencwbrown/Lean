module

public import Cutting.Degeneration.RadialJacobian
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Differential two-forms on the complex plane

We use the real orientation (1, I). The period-one convention divides
ordinary Cartesian area by 2π. A variable density keeps the form closed
by dimension, and a nowhere vanishing density makes it nondegenerate.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open scoped ContDiff

/-- The real alternating form dx ∧ dy. -/
def cartesianArea : ℂ [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := planeDet (v 0) (v 1)
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;> simp [planeDet] <;> ring
  map_update_smul' := by
    intro _ v i a x
    fin_cases i <;> simp [planeDet] <;> ring
  map_eq_zero_of_eq' := by
    intro v i j h hij
    fin_cases i <;> fin_cases j <;> simp at h hij
    · rw [h]
      unfold planeDet
      ring
    · rw [h]
      unfold planeDet
      ring
  cont := by
    unfold planeDet
    fun_prop

/-- A two-form with density ρ relative to Cartesian area. -/
def planeForm (ρ : ℂ → ℝ) (q : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℝ := ρ q • cartesianArea

theorem planeForm_apply (ρ : ℂ → ℝ) (q : ℂ) (v : Fin 2 → ℂ) :
    planeForm ρ q v = ρ q * planeDet (v 0) (v 1) := rfl

theorem planeForm_contDiff (ρ : ℂ → ℝ) (h : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (planeForm ρ) :=
  h.smul contDiff_const

theorem planeForm_nondegenerate (ρ : ℂ → ℝ) (q : ℂ) (h : ρ q ≠ 0) (u : ℂ)
    (hu : ∀ v : ℂ, planeForm ρ q ![u, v] = 0) : u = 0 := by
  have hr := (mul_eq_zero.mp ((planeForm_apply ρ q _).symm.trans (hu Complex.I))).resolve_left h
  have hi := (mul_eq_zero.mp ((planeForm_apply ρ q _).symm.trans (hu 1))).resolve_left h
  exact Complex.ext (by simpa [planeDet] using hr) (by simpa [planeDet] using hi)

theorem planeForm_closed (ρ : ℂ → ℝ) : extDeriv (planeForm ρ) = 0 := by
  funext q
  ext v
  apply (extDeriv (planeForm ρ) q).toAlternatingMap.map_linearDependent
  intro h
  have hle := LinearIndependent.fintype_card_le_finrank h
  simp [Complex.finrank_real_complex] at hle

/-- The standard form in period-one angular coordinates. -/
def standardForm : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ := planeForm (fun _ => (2 * Real.pi)⁻¹)

theorem standardForm_apply (q : ℂ) (v : Fin 2 → ℂ) :
    standardForm q v = (2 * Real.pi)⁻¹ * planeDet (v 0) (v 1) := rfl

end Cutting.Degeneration

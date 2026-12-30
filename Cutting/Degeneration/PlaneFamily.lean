module

public import Cutting.Degeneration.PlaneReduction
public import Cutting.Degeneration.RegularFamily
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The entire edge in the example of the cut of T*ℙ² -/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.ProjectivePlane

open Cutting.Degeneration.Transport

/-- The first column is the central axis. The second completes it
to a basis of the plane of products with zero sum. -/
def transportAxis : Axis Unit →L[ℂ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun b => ![b.1, b.1 + b.2 (), -2 * b.1 - b.2 ()]
    map_add' := by
      intro a b
      funext i
      fin_cases i <;> simp <;> ring
    map_smul' := by
      intro r a
      funext i
      fin_cases i <;> simp <;> ring }

theorem transportAxis_injective : Function.Injective transportAxis := by
  intro a b h
  have hq : a.1 = b.1 := congrFun h 0
  have hv : a.1 + a.2 () = b.1 + b.2 () := congrFun h 1
  rw [hq] at hv
  exact Prod.ext hq (funext fun j => by cases j; exact add_left_cancel hv)

theorem barycentre_family : RegularFamily transportAxis barycentreLevel 1 :=
  regularFamily transportAxis_injective barycentre_regular

theorem outer_family : RegularFamily transportAxis outerLevel 1 :=
  regularFamily transportAxis_injective outer_regular

/-- Representatives of q = 0 on the central fibre. The positive
z-coordinates fix the three pair phases. -/
def edgePoint (U y : ℂ) : Ambient (Fin 3) Unit :=
  (0, fun _ => (Real.sqrt (2 / 3) : ℂ), 0, fun _ => U, y)

theorem edgePoint_mem (U y : ℂ) (hedge : coordMoment y + coordMoment U = 1) :
    edgePoint U y ∈ joint transportAxis barycentreLevel 1 := by
  refine ⟨⟨0, ?_, ?_⟩, funext fun i => ?_, ?_⟩
  · rw [map_zero]
    funext i
    simp [edgePoint, products]
  · change (1 - (0 : ℂ)) • (0 : Unit → ℂ) = (0 : ℂ) • (fun _ : Unit => U)
    simp
  · norm_num [balance, edgePoint, coordMoment, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), barycentreLevel]
  · simpa [amount, edgePoint, coordMoment] using hedge

/-- No condition on either of the two remaining phases. In particular
the section exists through both ends of the edge h + k₂ = 1. -/
theorem edge_local_section (U y : ℂ) (hedge : coordMoment y + coordMoment U = 1) :
    ∃ (D : Set ℂ) (σ : ℂ → Ambient (Fin 3) Unit), IsOpen D ∧ 0 ∈ D ∧
      ContDiffOn ℝ ∞ σ D ∧ σ 0 = edgePoint U y ∧
      Set.MapsTo σ D (joint transportAxis barycentreLevel 1) ∧
      (∀ t ∈ D, (σ t).1 = t) ∧ ∀ t ∈ D, ∀ u, (fderiv ℝ σ t u).1 = u :=
  joint_local_section transportAxis_injective barycentre_regular (edgePoint_mem U y hedge)

end Cutting.Degeneration.ProjectivePlane

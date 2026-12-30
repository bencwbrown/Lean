module

public import Cutting.Degeneration.FamilyVelocity
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A curve lifting the affine variation of a product

A surviving entry can vary affinely, with the other determined by
division. When both entries vanish and both velocities are zero,
the constant pair gives the required lift.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

private theorem affine_pair_deriv (z u : ℂ) :
    HasDerivAt (fun h : ℝ => z + (h : ℂ) * u) u 0 := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
    ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const u).const_add z

private theorem curve_of_left {z w u v : ℂ} (hz : z ≠ 0) :
    ∃ a b : ℝ → ℂ, a 0 = z ∧ b 0 = w ∧ HasDerivAt a u 0 ∧ HasDerivAt b v 0 ∧
      ∀ᶠ h in 𝓝 0, a h * b h = z * w + (h : ℂ) * (u * w + z * v) := by
  let a := fun h : ℝ => z + (h : ℂ) * u
  let d := fun h : ℝ => z * w + (h : ℂ) * (u * w + z * v)
  have ha : a 0 = z := by simp [a]
  have hd : d 0 = z * w := by simp [d]
  have hne : a 0 ≠ 0 := ha ▸ hz
  have ha' : HasDerivAt a u 0 := affine_pair_deriv z u
  have hd' : HasDerivAt d (u * w + z * v) 0 := affine_pair_deriv _ _
  refine ⟨a,d / a,ha,?_,ha',?_,?_⟩
  · rw [Pi.div_apply, ha, hd, mul_div_cancel_left₀ _ hz]
  · have H := hd'.div ha' hne
    rw [ha, hd, show ((u * w + z * v) * z - z * w * u) / z ^ 2 = v by
      field_simp
      ring] at H
    exact H
  · filter_upwards [ha'.continuousAt.eventually_ne hne] with h hh
    exact mul_div_cancel₀ _ hh

theorem pair_velocity_curve {z w u v : ℂ} (hz : z = 0 → w = 0 → u = 0 ∧ v = 0) :
    ∃ a b : ℝ → ℂ, a 0 = z ∧ b 0 = w ∧ HasDerivAt a u 0 ∧ HasDerivAt b v 0 ∧
      ∀ᶠ h in 𝓝 0, a h * b h = z * w + (h : ℂ) * (u * w + z * v) := by
  by_cases h₁ : z = 0
  · by_cases h₂ : w = 0
    · obtain ⟨rfl,rfl⟩ := hz h₁ h₂
      exact ⟨fun _ => z, fun _ => w, rfl, rfl, hasDerivAt_const _ _, hasDerivAt_const _ _,
        Eventually.of_forall fun h => by simp⟩
    · obtain ⟨b,a,hb,ha,hb',ha',h⟩ := curve_of_left (w := z) (u := v) (v := u) h₂
      refine ⟨a,b,ha,hb,ha',hb',?_⟩
      filter_upwards [h] with s hs
      rw [mul_comm, hs]
      ring
  · exact curve_of_left h₁

end Cutting.Degeneration.Transport

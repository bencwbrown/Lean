module

public import Cutting.Degeneration.ContinuousLimit
public import Cutting.Degeneration.VariationBound
public import Cutting.Degeneration.FlatSpeed
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp

/-!
# Length and uniform convergence in the two ambient metrics

The integral of the flat speed gives the period-one length. Only
the passage to the ambient product norm incurs the factor √(2π).
Measurability follows by taking the derivative on the real line,
irrespective of what the path was assigned at nonpositive times.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

open Set MeasureTheory

namespace GradientRate

/-- The same exponent, with the constant for the product norm. -/
def ambient (R : GradientRate) : GradientRate :=
  ⟨R.a / Real.sqrt (2 * Real.pi), R.γ,
    div_pos R.ha (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)), R.hγ, R.hγ1⟩

theorem ambient_speed (R : GradientRate) (t : ℝ) :
    R.ambient.speed t = Real.sqrt (2 * Real.pi) * R.speed t := by
  simp only [speed, ambient, div_mul_eq_mul_div, div_div_eq_mul_div, one_mul, mul_one_div]

theorem ambient_radius (R : GradientRate) (t : ℝ) :
    R.ambient.radius t = Real.sqrt (2 * Real.pi) * R.radius t := by
  simp only [radius, ambient, div_mul_eq_mul_div, div_div_eq_mul_div, ← mul_div_assoc]
  rw [mul_comm]

end GradientRate

variable {ι κ X : Type*} [Fintype ι] [Fintype κ]
variable {F : ℝ → X → Ambient ι κ} {R : GradientRate} {δ t : ℝ}

/-- A bound on velocities for strictly positive times only. -/
def SpeedBound (F : ℝ → X → Ambient ι κ) (R : GradientRate) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ x u, u ∈ Ioc 0 δ → ∃ v,
    HasDerivAt (fun t => F t x) v u ∧ flatSpeed v ≤ R.speed u

namespace SpeedBound

variable (h : SpeedBound F R δ)
include h

theorem remaining_length (x : X) (ht : 0 ≤ t) (hd : t ≤ δ) :
    let v := fun u => flatSpeed (deriv (fun s => F s x) u)
    IntervalIntegrable v volume 0 t ∧ (∫ u in (0 : ℝ)..t, v u) ≤ R.radius t := by
  refine R.integral_le ht ?_ ?_
  · let _ : MeasurableSpace (Ambient ι κ) := borel _
    let _ : BorelSpace (Ambient ι κ) := ⟨rfl⟩
    exact (flatSpeed_continuous.measurable.comp (measurable_deriv (fun s => F s x))).aestronglyMeasurable
  · intro u hu
    obtain ⟨v,hv,hb⟩ := h.2 x u ⟨hu.1,hu.2.trans hd⟩
    rw [hv.deriv]
    exact ⟨flatSpeed_nonneg _,hb⟩

theorem control : TailControl F R.ambient δ := by
  refine ⟨h.1,?_⟩
  intro x s t hs hst ht
  refine R.ambient.dist_le (f := fun u => F u x) hs hst ?_
  intro u hu
  obtain ⟨v,hv,hb⟩ := h.2 x u ⟨hs.trans_le hu.1, hu.2.trans ht⟩
  rw [R.ambient_speed]
  exact ⟨v,hv,(norm_le_flatSpeed v).trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))⟩

/-- Variation of the extended path in the product norm, including
the interval endpoint where no derivative was assumed. -/
theorem variation (x : X) (hd : t ≤ δ) :
    eVariationOn (fun u => extendFlow F (u,x)) (Icc 0 t) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * R.radius t) := by
  have HB := length_le_of_dist_le (s := 0) (t := t) (f := fun u => extendFlow F (u,x))
    (b := R.ambient.radius)
    (fun _ hs _ ht hst => h.control.dist_extendFlow x hs.1 hst (ht.2.trans hd))
  rwa [R.ambient.radius_zero, sub_zero, R.ambient_radius] at HB

theorem distance (x : X) (ht : 0 < t) (hd : t ≤ δ) :
    dist (endpoint F x) (F t x) ≤ Real.sqrt (2 * Real.pi) * R.radius t := by
  rw [← R.ambient_radius]
  exact h.control.dist_endpoint x ht hd

end SpeedBound

end Cutting.Degeneration.Transport

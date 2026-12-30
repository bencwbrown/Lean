module

public import Cutting.Degeneration.PositiveVelocity
public import Cutting.Degeneration.VelocityEquations
public import Cutting.Degeneration.FamilyGradient
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# The metric dual of Re τ on the positive fibres

Even at a zero pair, any velocity can be replaced by one that vanishes
there, without changing its parameter component. The difference is
orthogonal to the entire subspace of such velocities. Taking the metric
dual on that subspace therefore tests correctly against all velocities.
This proves existence at a point, without assuming smooth dependence
as the set of zero pairs changes.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {p X Y : Ambient ι κ} {b : Axis κ}

open scoped Classical in
private def omitZeroPairs (p X : Ambient ι κ) : Ambient ι κ :=
  (X.1, fun i => if p.2.1 i = 0 ∧ p.2.2.1 i = 0 then 0 else X.2.1 i,
    fun i => if p.2.1 i = 0 ∧ p.2.2.1 i = 0 then 0 else X.2.2.1 i,
    X.2.2.2)

private theorem omitZeroPairs_mem (hL : Function.Injective L) (hp : products p = L b)
    (hX : FamilyVelocity L p X) : omitZeroPairs p X ∈ stratumVelocities L p b := by
  obtain ⟨B,hB,hu⟩ := family_velocity_equations hL hp hX
  refine ⟨?_, B, ?_, hu⟩
  · intro i hz hw
    simp [omitZeroPairs, hz, hw]
  · intro i
    rw [← hB i]
    by_cases h : p.2.1 i = 0 ∧ p.2.2.1 i = 0
    · simp [omitZeroPairs, h.1, h.2]
    · simp [omitZeroPairs, h]

private theorem omitZeroPairs_pair (hY : Y ∈ stratumVelocities L p b) (X : Ambient ι κ) :
    flatMetric ι κ Y (omitZeroPairs p X) = flatMetric ι κ Y X := by
  have he (i) :
      planeDot (Y.2.1 i) ((omitZeroPairs p X).2.1 i) = planeDot (Y.2.1 i) (X.2.1 i) ∧
      planeDot (Y.2.2.1 i) ((omitZeroPairs p X).2.2.1 i) = planeDot (Y.2.2.1 i) (X.2.2.1 i) := by
    by_cases h : p.2.1 i = 0 ∧ p.2.2.1 i = 0
    · obtain ⟨hz,hw⟩ := hY.1 i h.1 h.2
      simp [planeDot, hz, hw]
    · simp [omitZeroPairs, h]
  rw [flatMetric_apply, flatMetric_apply,
    Finset.sum_congr rfl (fun i _ => (he i).1), Finset.sum_congr rfl (fun i _ => (he i).2)]
  rfl

theorem positive_gradient_exists (hL : Function.Injective L) (hp : p ∈ family L)
    (ht : p.1 ≠ 0) : ∃ g, IsFamilyGradient L p g := by
  obtain ⟨b,he,hu⟩ := hp
  let S := stratumVelocities L p b
  let G := (flatMetric ι κ).bilinearComp S.subtypeL S.subtypeL
  let η : S →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ _ _).comp S.subtypeL)
  have hG (v : S) (hv : v ≠ 0) : 0 < G v v :=
    flatMetric_pos (show v.val ≠ 0 from fun h => hv (Subtype.ext h))
  let g : S := metricDual G η
  refine ⟨g.val, stratumVelocity_realised he hu ht g.property, ?_⟩
  intro X hX
  rw [← omitZeroPairs_pair g.property X]
  exact metricDual_spec hG η ⟨omitZeroPairs p X, omitZeroPairs_mem hL he hX⟩

/-- The ambient representative already used on regular levels is the
gradient in the sense of testing against all actual curve velocities
at every point with nonzero parameter. -/
theorem positive_gradient_spec (hL : Function.Injective L) (hp : p ∈ family L)
    (ht : p.1 ≠ 0) : IsFamilyGradient L p (familyGradient L p) :=
  Classical.epsilon_spec (positive_gradient_exists hL hp ht)

end Cutting.Degeneration.Transport

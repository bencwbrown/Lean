module

public import Cutting.Degeneration.RegularTransport

/-!
# Varying a regular residual value

The sign chart depends only on the signs of the moment differences.
Consequently nearby initial points away from the walls can be studied
using the same differential equation, even when their moments differ.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)}

/-- A change in the values of the differences that preserves the sign
choices changes neither the chart nor the integral curves in it. -/
theorem fieldTransport_signs {ℓ ℓ' : ι → ℝ} {t : ℝ} {a a' : Ambient ι κ}
    (hs : ∀ i, 0 < ℓ i ↔ 0 < ℓ' i) (ht : FieldTransport L ℓ t a a') :
    FieldTransport L ℓ' t a a' := by
  have hw : writeChart L ℓ = writeChart L ℓ' := by
    funext b
    simp only [writeChart, hs]
  have hv : gradientHamiltonian L ℓ = gradientHamiltonian L ℓ' := by
    funext b
    simp only [gradientHamiltonian, fieldFactor, gradSq, gradRe, inducedMetric, chartTangent, hw]
  unfold FieldTransport at ht ⊢
  rwa [hw, hv] at ht

omit [Fintype ι] [Fintype κ] in
theorem balance_continuous : Continuous (balance (ι := ι) (κ := κ)) := by
  have hc := coordMoment_contDiff.continuous
  unfold balance
  fun_prop

omit [Fintype κ] in
/-- Finiteness lets us preserve every sign on one neighbourhood of a
point away from the arrangement walls. -/
theorem eventually_signs {a : Ambient ι κ} (ha : ∀ i, balance a i ≠ 0) :
    ∀ᶠ y in 𝓝 a, ∀ i, 0 < balance y i ↔ 0 < balance a i := by
  refine eventually_all.mpr fun i => ?_
  have hc : ContinuousAt (fun y => balance y i) a :=
    ((continuous_apply i).comp balance_continuous).continuousAt
  rcases lt_or_gt_of_ne (ha i) with h | h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
    exact iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge h.le)
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
    exact iff_of_true hy h

end Cutting.Degeneration.Transport

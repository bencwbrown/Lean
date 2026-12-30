module

public import Cutting.Degeneration.CutPolytopeImage
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Integral residual circle pairings

The chosen splitting expresses each residual label as a weighted sum
of the translated pair balances. The translation disappears on
differentiating along the affine slice, so the same integer weights
give the Hamiltonian pairing for the corresponding residual circle.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ]

theorem residualLabel_smooth {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (lam : ι → ℤ) (hU : Function.Injective U) :
    ContDiff ℝ ∞ (residualLabel lam hU) :=
  (U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hU)).choose
    |>.toContinuousLinearMap.contDiff |>.comp (contDiff_id.sub contDiff_const)

variable [DecidableEq σ] (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ)
    (hU : Function.Injective U) (W B : σ → ι → ℤ)
    (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
    (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)

include hw hsplit

theorem residualLabel_sum {ℓ : ι → ℝ} (ha : ℓ ∈ affineBalances U lam) (k : σ) :
    (∑ i, (B k i : ℝ) * (ℓ i - (lam i : ℝ))) = residualLabel lam hU ℓ k := by
  obtain ⟨x,rfl⟩ := ha
  rw [residualLabel_apply]
  have hreal (j : σ) : (∑ i, (W j i : ℝ) * (B k i : ℝ)) =
      if j = k then (1 : ℝ) else 0 := by exact_mod_cast hsplit j k
  have hsum (j : σ) : (∑ i, (B k i : ℝ) * (x j * (W j i : ℝ))) =
      x j * (if j = k then (1 : ℝ) else 0) := by
    rw [← hreal,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_assoc _ _ _)
  simp only [add_sub_cancel_right,hw,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hsum]

theorem residual_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E → ι → ℝ) {x : E} (hb : DifferentiableAt ℝ b x)
    (ha : ∀ y, b y ∈ affineBalances U lam) (v : E) (k : σ) :
    (∑ i, (B k i : ℝ) * fderiv ℝ b x v i) = fderiv ℝ (residualLabel lam hU ∘ b) x v k := by
  have hi := hasFDerivAt_pi'.mp hb.hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hi i).sub_const (lam i : ℝ)).const_mul (B k i : ℝ)
  have hl : DifferentiableAt ℝ (residualLabel lam hU ∘ b) x :=
    ((residualLabel_smooth lam hU).differentiable (by simp) _).comp x hb
  have hd := hasFDerivAt_pi'.mp hl.hasFDerivAt k
  have he := hs.unique (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun y => residualLabel_sum U lam hU W B hw hsplit (ha y) k))
  have hv := DFunLike.congr_fun he v
  rw [sum_apply] at hv
  exact hv

end Cutting.Degeneration.Transport


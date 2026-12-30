module

public import Cutting.Degeneration.StageAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Real dimension of the slice in both presentations

Each kernel generator contributes three real hyperkähler equations
and one angular condition. The cutting line contributes two real
coordinates, one moment equation and one further angular condition.
Thus both slices have real dimension four times the residual rank.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)

private theorem parameter_dimension (hi : Function.Injective (normalMap W)) :
    Module.finrank ℝ ((ι → ℝ) ⧸ (normalMap W).range) + Fintype.card σ = Fintype.card ι := by
  have h := (normalMap W).range.finrank_quotient_add_finrank
  rwa [LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Module.finrank_pi] at h

private theorem Lie_dimension :
    Module.finrank ℝ (hyperLie (normalMap W)) =
      Module.finrank ℝ ((ι → ℝ) ⧸ (normalMap W).range) := by
  let V := hyperLie (normalMap W)
  have h := (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] V →L[ℝ] ℝ).finrank_eq
  exact ((show Module.finrank ℝ (V →ₗ[ℝ] ℝ) = Module.finrank ℝ V from Subspace.dual_finrank_eq).symm.trans h).trans
    (hyperDualEquiv (normalMap W)).toLinearEquiv.finrank_eq.symm

theorem hyper_dimension {p : (ι → ℂ) × (ι → ℂ)} (hi : Function.Injective (normalMap W))
    (B : ((ι → ℂ) × (ι → ℂ)) →L[ℝ] hyperLie (normalMap W))
    (ho : Function.Surjective (fderiv ℝ (fun x => (hyperMoment (normalMap W) x, B x)) p)) :
    Module.finrank ℝ (fderiv ℝ (fun x => (hyperMoment (normalMap W) x, B x)) p).ker =
      4 * Fintype.card σ := by
  let D := fderiv ℝ (fun x => (hyperMoment (normalMap W) x, B x)) p
  have h := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ho,finrank_top] at h
  simp only [Module.finrank_prod,Module.finrank_pi_fintype,Complex.finrank_real_complex,
    Lie_dimension W,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  have hr := parameter_dimension W hi
  change Module.finrank ℝ D.toLinearMap.ker = _
  omega

theorem stage_dimension {p : StageAmbient ι} (hi : Function.Injective (normalMap W))
    (B : StageAmbient ι →L[ℝ] stageLie W)
    (ho : Function.Surjective (fderiv ℝ (fun x => (combinedCutMoment (normalMap W) x, B x)) p)) :
    Module.finrank ℝ (fderiv ℝ (fun x => (combinedCutMoment (normalMap W) x, B x)) p).ker =
      4 * Fintype.card σ := by
  let D := fderiv ℝ (fun x => (combinedCutMoment (normalMap W) x, B x)) p
  have h := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ho,finrank_top] at h
  simp only [stageLie,Module.finrank_prod,Module.finrank_pi_fintype,
    Complex.finrank_real_complex,Lie_dimension W,Module.finrank_self,Finset.sum_const,
    Finset.card_univ,smul_eq_mul] at h
  have hr := parameter_dimension W hi
  change Module.finrank ℝ D.toLinearMap.ker = _
  omega

end Cutting.Degeneration.Transport

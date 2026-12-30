module

public import Cutting.Degeneration.CutWeights
public import Cutting.Degeneration.CutProjection
import Mathlib.Data.Matrix.Mul

/-!
# The idempotent integral projection for the cut

For the regular slice we need the rows of the cut weights to act as
a projection. A right inverse for the normals supplies exactly this
extra identity. The same calculation gives the integer and real kernels.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Matrix
variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

section Linear

variable {R : Type} [CommRing R] [DecidableEq ι]

private def residualMatrix (W : σ → ι → R) : Matrix ι σ R :=
  Matrix.of fun i k => W k i

private def sliceMatrix (W B : σ → ι → R) : Matrix ι ι R :=
  1 - residualMatrix W * Matrix.of B

private theorem sliceMatrix_kills (W B : σ → ι → R)
    (hs : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0) :
    sliceMatrix W B * residualMatrix W = 0 := by
  have he : Matrix.of B * residualMatrix W = 1 := by
    ext k j
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [residualMatrix, Matrix.of_apply,mul_comm (B k _),hs,eq_comm]
  rw [sliceMatrix,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,he,Matrix.mul_one,sub_self]

private theorem sliceMatrix_kernel (W B : σ → ι → R)
    (hs : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0) (v : ι → R) :
    (∀ j, ∑ i, sliceMatrix W B j i * v i = 0) ↔
      ∃ x : σ → R, ∀ i, v i = ∑ j, x j * W j i := by
  have he (x : σ → R) : (∀ i, v i = ∑ j, x j * W j i) ↔ v = residualMatrix W *ᵥ x := by
    simp only [funext_iff,mulVec, dotProduct,residualMatrix,Matrix.of_apply,mul_comm (x _)]
  simp_rw [he]
  change (∀ j, (sliceMatrix W B *ᵥ v) j = (0 : ι → R) j) ↔ _
  rw [← funext_iff]
  constructor
  · intro h
    rw [sliceMatrix,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero,← Matrix.mulVec_mulVec] at h
    exact ⟨_,h⟩
  rintro ⟨x,rfl⟩
  rw [Matrix.mulVec_mulVec,sliceMatrix_kills W B hs,Matrix.zero_mulVec]

end Linear

omit [Fintype σ] [Fintype ι] [DecidableEq σ] in
private theorem power_total (θ : Circle) (v : σ → ℤ) (s : Finset σ) :
    θ ^ (∑ i ∈ s, v i) = ∏ i ∈ s, θ ^ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi h => rw [Finset.prod_insert hi,Finset.sum_insert hi,_root_.zpow_add,h]

omit [DecidableEq σ] in
private theorem sliceMatrix_phases [DecidableEq ι] (W B : σ → ι → ℤ)
    (u : ι → Circle) (i : ι) :
    (∏ j, u j ^ sliceMatrix W B j i) = (u / phaseSection B (phaseMap W u)) i := by
  simp only [sliceMatrix,residualMatrix,Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply,
    Matrix.of_apply,_root_.zpow_sub,← div_eq_mul_inv,Finset.prod_div_distrib,Pi.div_apply,phaseSection_apply,
    phaseMap_apply,power_total,← Finset.prod_zpow,← _root_.zpow_mul]
  congr 1
  · simp [apply_ite]
  rw [Finset.prod_comm]

theorem exists_cutProjection_idempotent (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ)
    (W : σ → ι → ℤ) (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0) :
    ∃ P : ι → ι → ℤ, CutWeights P (latticeMap W) lam (affineBalances U lam) (phaseMap W).ker ∧
      ∀ j k, ∑ i, P j i * P i k = P j k := by
  classical
  refine ⟨sliceMatrix W B,⟨?_,?_,?_⟩,?_⟩
  · intro v
    rw [sliceMatrix_kernel W B hsplit]
    exact exists_congr fun _ => funext_iff.symm
  · intro v
    have hr (j k : σ) : ∑ i, (W j i : ℝ) * (B k i : ℝ) =
        if j = k then (1 : ℝ) else 0 := by exact_mod_cast hsplit j k
    have he (j i : ι) : ((sliceMatrix W B j i : ℤ) : ℝ) =
        sliceMatrix (fun j i => (W j i : ℝ)) (fun k i => (B k i : ℝ)) j i := by
      simp [sliceMatrix,residualMatrix,Matrix.one_apply,Matrix.mul_apply]
    simp only [he]
    rw [sliceMatrix_kernel (fun j i => (W j i : ℝ)) (fun k i => (B k i : ℝ)) hr
      (fun i => v i - (lam i : ℝ))]
    apply exists_congr
    intro x
    simp only [funext_iff,hw,sub_eq_iff_eq_add,eq_comm]
  · intro r
    simp only [sliceMatrix_phases,MonoidHom.mem_ker]
    constructor
    · rintro ⟨u,hu⟩
      rw [funext hu,map_div,phaseMap_section W B hsplit,div_self']
    intro hr
    exact ⟨r,by simp [hr]⟩
  have he : sliceMatrix W B * sliceMatrix W B = sliceMatrix W B := by
    conv_lhs => rhs; unfold sliceMatrix
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sliceMatrix_kills W B hsplit,
      Matrix.zero_mul,sub_zero]
  exact fun j k => congrFun (congrFun he j) k

end Cutting.Degeneration.Transport

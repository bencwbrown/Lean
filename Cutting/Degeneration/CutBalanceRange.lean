module

public import Cutting.Degeneration.CutVertical
import Mathlib.Tactic.Ring

/-!
# Reading off the linearised moment equations

Pairing with every compact gauge velocity detects the cutting
moment and all linear combinations of balances annihilating U.
The integral splitting identifies the common kernel with im U.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {W : σ → ι → ℤ}
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {d t : ℝ} {p v : Ambient ι κ}

variable [DecidableEq σ]

omit [Fintype κ] in
theorem balance_in_range (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (b : ι → ℝ) (hb : ∀ r : ι → ℝ, (∀ j, ∑ i, (W j i : ℝ) * r i = 0) →
      ∑ i, r i * b i = 0) : ∃ a, U a = b := by
  classical
  have hs (j k) : ∑ i, (W j i : ℝ) * (B k i : ℝ) = if j = k then 1 else 0 := by
    exact_mod_cast hsplit j k
  refine ⟨fun k => ∑ i, (B k i : ℝ) * b i,funext fun l => ?_⟩
  let r := fun i => (if i = l then 1 else 0 : ℝ) - ∑ k, (W k l : ℝ) * (B k i : ℝ)
  have hr (j) : ∑ i, (W j i : ℝ) * r i = 0 := by
    simp only [r,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum]
    simp_rw [mul_left_comm (W j _ : ℝ) (W _ l : ℝ)]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,hs]
  have h := hb r hr
  simp only [r,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_mul] at h
  rw [Finset.sum_comm] at h
  rw [hw,sub_eq_zero.mp h]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem gauge_annihilator (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hv : ∀ (r : ι → ℝ) (c : ℝ), (∀ j, ∑ i, (W j i : ℝ) * r i = 0) →
      flatForm ι κ ![v,gaugeVelocity p r c] = 0) :
    fderiv ℝ amount p v = 0 ∧ ∃ a, U a = fderiv ℝ balance p v := by
  have h (r : ι → ℝ) (c : ℝ) (hr : ∀ j, ∑ i, (W j i : ℝ) * r i = 0) :
      (∑ i, r i * fderiv ℝ balance p v i) + c * fderiv ℝ amount p v = 0 := by
    have he := flatForm_rotation p v r c 0
    simp only [add_zero,zero_mul] at he
    exact (div_eq_zero_iff.mp (he.symm.trans (hv r c hr))).resolve_right
      (mul_pos zero_lt_two Real.pi_pos).ne'
  exact ⟨by simpa using h 0 1 (by simp),
    balance_in_range hw B hsplit _ (fun r hr => by simpa using h r 0 hr)⟩

end Cutting.Degeneration.Transport

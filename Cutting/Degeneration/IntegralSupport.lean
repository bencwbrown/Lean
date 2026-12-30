module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Ring

/-!
# Integral witnesses for nonnegative real solutions of torus weight equations

Approximate the identity on ℝ by ℚ-linear maps into ℚ. This preserves
every homogeneous integral relation exactly. On any finite list of
nonnegative numbers it also preserves the support eventually. Clearing
denominators gives an integral witness, and applying this argument to
an entire sequence lets us test arbitrary real linear functionals.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration

private theorem rational_linear_approximation :
    ∃ q : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x, Tendsto (fun n => (q n x : ℝ)) atTop (𝓝 x) := by
  let b := Module.Free.chooseBasis ℚ ℝ
  choose f _ _ hf using fun i => Real.exists_seq_rat_strictMono_tendsto (b i)
  refine ⟨fun n => b.constr ℚ (fun i => f i n), fun x => ?_⟩
  have he := b.linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at he
  simp only [Module.Basis.constr_apply, Finsupp.sum, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
  conv_rhs => rw [← he]
  simp only [Rat.smul_def]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hf i)

variable {I J : Type*} [Fintype I]

private theorem clear_nonneg_denominators (q : I → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ D : ℝ, 0 < D ∧ ∃ n : I → ℕ, ∀ i, (n i : ℝ) = D * (q i : ℝ) := by
  let D := ∏ i, (q i).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (q i).den_ne_zero
  have h (i : I) : ∃ m : ℕ, (m : ℝ) = (D : ℝ) * (q i : ℝ) := by
    obtain ⟨k,hk⟩ := show (q i).den ∣ D from
      Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    have h₁ : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_ne_zero
    have h₂ : ((q i).num.toNat : ℝ) = ((q i).num : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq i))]
    refine ⟨(q i).num.toNat * k, ?_⟩
    rw [Nat.cast_mul,h₂,hk,Nat.cast_mul,Rat.cast_def, mul_assoc,mul_left_comm ((q i).den : ℝ),
      mul_div_cancel₀ _ h₁,mul_comm]
  choose n hn using h
  exact ⟨D,Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD),n,hn⟩

variable (W : J → I → ℤ) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
  (hW : ∀ j, ∑ i, (W j i : ℝ) * a i = 0)

include ha hW

/-- Nonnegative integral solutions, rescaled by a positive number,
approximate a given nonnegative real solution on its exact support. -/
theorem integral_support_approx :
    ∃ y : ℕ → I → ℝ, (∀ i, Tendsto (fun k => y k i) atTop (𝓝 (a i))) ∧
      ∀ᶠ k in atTop, ∃ n : I → ℕ, (∀ j, ∑ i, W j i * (n i : ℤ) = 0) ∧
        (∀ i, 0 < n i ↔ 0 < a i) ∧ ∃ D : ℝ, 0 < D ∧ ∀ i, (n i : ℝ) = D * y k i := by
  obtain ⟨q,hq⟩ := rational_linear_approximation
  let y := fun k i => (q k (a i) : ℝ)
  refine ⟨y,fun i => hq _,?_⟩
  have he : ∀ᶠ k in atTop, ∀ i, 0 ≤ y k i ∧ (0 < y k i ↔ 0 < a i) := by
    apply eventually_all.mpr
    intro i
    rcases (ha i).eq_or_lt with h | h
    · exact Eventually.of_forall fun k => by simp [y, ← h]
    filter_upwards [(hq (a i)).eventually (lt_mem_nhds h)] with k hk
    exact ⟨le_of_lt hk, iff_of_true hk h⟩
  filter_upwards [he] with k hk
  obtain ⟨D,hD,n,hn⟩ := clear_nonneg_denominators (fun i => q k (a i))
    (fun i => Rat.cast_nonneg (K := ℝ) |>.mp (hk i).1)
  refine ⟨n,fun j => ?_,fun i => ?_,D,hD,hn⟩
  · have hs : ∑ i, (W j i : ℝ) * y k i = 0 := by
      have hv := congrArg (q k) (hW j)
      simp only [map_sum, ← zsmul_eq_mul, map_zsmul, map_zero] at hv
      simp only [zsmul_eq_mul] at hv
      unfold y
      exact_mod_cast hv
    have ht : ∑ i, (W j i : ℝ) * (n i : ℝ) = 0 := by
      calc
        _ = D * ∑ i, (W j i : ℝ) * y k i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hn]; exact mul_left_comm _ _ _
        _ = 0 := by rw [hs,mul_zero]
    exact_mod_cast ht
  · rw [← Nat.cast_pos (α := ℝ),hn,mul_pos_iff_of_pos_left hD]
    exact (hk i).2

theorem integral_support :
    ∃ n : I → ℕ, (∀ j, ∑ i, W j i * (n i : ℤ) = 0) ∧ ∀ i, 0 < n i ↔ 0 < a i := by
  obtain ⟨_,_,h⟩ := integral_support_approx W a ha hW
  obtain ⟨_,n,hn,hs,_⟩ := h.exists
  exact ⟨n,hn,hs⟩

theorem integral_support_pairing (b : I → ℝ)
    (hb : ∀ n : I → ℕ, (∀ j, ∑ i, W j i * (n i : ℤ) = 0) →
      (∀ i, 0 < n i ↔ 0 < a i) → ∑ i, (n i : ℝ) * b i = 0) :
    ∑ i, a i * b i = 0 := by
  obtain ⟨y,hy,he⟩ := integral_support_approx W a ha hW
  have ht : Tendsto (fun k => ∑ i, y k i * b i) atTop (𝓝 (∑ i, a i * b i)) :=
    tendsto_finsetSum _ fun i _ => (hy i).mul tendsto_const_nhds
  refine tendsto_nhds_unique_of_eventuallyEq ht (tendsto_const_nhds (x := (0 : ℝ))) ?_
  filter_upwards [he] with k h
  obtain ⟨n,hn,hs,D,hD,hy'⟩ := h
  have hz := hb n hn hs
  simp only [hy',mul_assoc,← Finset.mul_sum] at hz
  exact (mul_eq_zero.mp hz).resolve_left hD.ne'

end Cutting.Degeneration

module

public import Cutting.Degeneration.AffineBalances
public import Cutting.Degeneration.ResidualPhases
import Mathlib.Tactic.Linarith

/-!
# One integral projection for the cut equations

From a splitting of the normals we obtain the projection I − WᵀB.
Its integer kernel is the character lattice of the residual torus.
Its translated real kernel describes the affine balances. Passing to
circle coordinates gives the homomorphism u ↦ u / Bᵀ(Wu), with image
the entire kernel of the residual phase map.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ]

def latticeMap (W : σ → ι → ℤ) : (σ → ℤ) →+ (ι → ℤ) where
  toFun x i := ∑ j, x j * W j i
  map_zero' := by funext i; simp
  map_add' := by intro x y; funext i; simp [add_mul, Finset.sum_add_distrib]

omit [Fintype ι] in
theorem latticeMap_apply (W : σ → ι → ℤ) (x : σ → ℤ) (i : ι) :
    latticeMap W x i = ∑ j, x j * W j i := rfl

omit [Fintype ι] in
/-- Boundedness of the original region rules out nonzero recession
directions, in particular those arising as differences of characters. -/
theorem latticeMap_bounded (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ)
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ C : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ C)
    (W : σ → ι → ℤ) (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ)) :
    ∀ x y, (∀ i, (lam + latticeMap W x) i ≤ (lam + latticeMap W y) i) → x = y := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨C,hC⟩ := hbox
  intro x y h
  let v := fun j => (y j : ℝ) - (x j : ℝ)
  have hv (i) : 0 ≤ U v i := by
    simp only [hw,v,sub_mul,Finset.sum_sub_distrib,sub_nonneg]
    have he : latticeMap W x i ≤ latticeMap W y i := le_of_add_le_add_left (h i)
    simp only [latticeMap_apply] at he
    exact_mod_cast he
  funext j
  suffices h0 : v j = 0 by
    have hh : (y j : ℝ) = (x j : ℝ) := sub_eq_zero.mp h0
    exact_mod_cast hh.symm
  by_contra hn
  let t := (|C| + |p j| + 1) / |v j|
  have ht : 0 ≤ t := by unfold t; positivity
  have hr (i) : 0 ≤ U (p + t • v) i + (lam i : ℝ) := by
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_right_comm]
    exact add_nonneg (hp i) (mul_nonneg ht (hv i))
  have he := abs_sub ((p + t • v) j) (p j)
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left,abs_mul,
    abs_of_nonneg ht,show t * |v j| = _ from div_mul_cancel₀ _ (abs_ne_zero.mpr hn)] at he
  have hb := hC _ hr j
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hb
  linarith only [he,hb,le_abs_self C]

variable [DecidableEq σ]

private theorem split_sum {R : Type} [CommRing R] (W B : σ → ι → R)
    (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (x : σ → R) (k : σ) : ∑ i, (∑ j, x j * W j i) * B k i = x k := by
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum,hsplit]

theorem latticeMap_injective (W B : σ → ι → ℤ)
    (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0) :
    Function.Injective (latticeMap W) := by
  intro x y h
  funext k
  rw [← split_sum W B hsplit x k,← split_sum W B hsplit y k]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * B k i) (congrFun h i)

private theorem projection_ker {R : Type} [CommRing R] [DecidableEq ι] (W B : σ → ι → R)
    (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (v : ι → R) :
    (∀ j, ∑ i, ((if i = j then 1 else 0) - ∑ k, W k j * B k i) * v i = 0) ↔
    ∃ x : σ → R, ∀ i, v i = ∑ j, x j * W j i := by
  have he (j) :
      (∑ i, ((if i = j then 1 else 0) - ∑ k, W k j * B k i) * v i) =
        v j - ∑ k, (∑ i, v i * B k i) * W k j := by
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
    congr 1
    · simp
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
      rw [mul_comm _ (v i),mul_comm (W k j),mul_assoc]
  simp only [he,sub_eq_zero]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨x,hx⟩ j
  simp only [hx,split_sum W B hsplit]

omit [Fintype σ] in
private theorem zpow_sum_eq (θ : Circle) (v : σ → ℤ) (s : Finset σ) :
    θ ^ (∑ i ∈ s, v i) = ∏ i ∈ s, θ ^ v i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]

private theorem projection_phases [DecidableEq ι] (W B : σ → ι → ℤ)
    (u : ι → Circle) (i : ι) :
    (∏ j, u j ^ ((if i = j then 1 else 0) - ∑ k, W k j * B k i)) =
      (u / phaseSection B (phaseMap W u)) i := by
  simp only [zpow_sub,← div_eq_mul_inv,Finset.prod_div_distrib,Pi.div_apply,phaseSection_apply,
    phaseMap_apply,zpow_sum_eq,← Finset.prod_zpow,← zpow_mul]
  congr 1
  · simp [apply_ite]
  rw [Finset.prod_comm]

theorem exists_cutProjection (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ)
    (W : σ → ι → ℤ) (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0) :
    ∃ P : ι → ι → ℤ,
    (∀ v : ι → ℤ, (∀ j, ∑ i, P j i * v i = 0) ↔ ∃ x, v = latticeMap W x) ∧
    (∀ v : ι → ℝ, (∀ j, ∑ i, (P j i : ℝ) * (v i - (lam i : ℝ)) = 0) ↔
      v ∈ affineBalances U lam) ∧
    (∀ r : ι → Circle, (∃ u : ι → Circle, ∀ i, r i = ∏ j, u j ^ P j i) ↔
      r ∈ (phaseMap W).ker) := by
  classical
  refine ⟨fun j i => (if i = j then 1 else 0) - ∑ k, W k j * B k i,?_,?_,?_⟩
  · intro v
    rw [projection_ker W B hsplit]
    exact exists_congr fun _ => funext_iff.symm
  · intro v
    have hr (j k : σ) : ∑ i, (W j i : ℝ) * (B k i : ℝ) =
        if j = k then (1 : ℝ) else 0 := by exact_mod_cast hsplit j k
    simp only [Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_one,Int.cast_zero]
    rw [projection_ker (fun j i => (W j i : ℝ)) (fun k i => (B k i : ℝ)) hr
      (fun i => v i - (lam i : ℝ))]
    apply exists_congr
    intro x
    simp only [funext_iff,hw,sub_eq_iff_eq_add,eq_comm]
  intro r
  simp only [projection_phases,MonoidHom.mem_ker]
  constructor
  · rintro ⟨u,hu⟩
    rw [funext hu,map_div,phaseMap_section W B hsplit,div_self']
  intro hr
  exact ⟨r,by simp [hr]⟩

end Cutting.Degeneration.Transport

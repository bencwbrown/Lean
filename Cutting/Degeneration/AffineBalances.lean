module

public import Cutting.Degeneration.Regular
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Admissible balances of an affine arrangement

The slack is a sum of convex functions. Boundedness and nonemptiness
of the original region exclude every nonzero recession direction.
This gives a uniform positive slack cost on the unit sphere, so every
finite slack budget cuts out a compact set of balances.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric Set Filter Topology

variable {ι σ : Type} (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ)

def affineBalances : Set (ι → ℝ) := Set.range (fun x i => U x i + (lam i : ℝ))

theorem affineBalances_convex : Convex ℝ (affineBalances U lam) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ a b _ _ hab
  refine ⟨a • x + b • y, funext fun i => ?_⟩
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [congrArg (fun t => t * (lam i : ℝ)) hab]

variable [Fintype ι]

theorem realSlack_continuous : Continuous (realSlack (ι := ι)) :=
  continuous_finsetSum _ fun i _ => continuous_const.max (continuous_apply i).neg

theorem realSlack_convexOn {S : Set (ι → ℝ)} (hS : Convex ℝ S) :
    ConvexOn ℝ S realSlack := by
  refine ⟨hS, ?_⟩
  intro x _ y _ a b ha hb _
  simp only [realSlack, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => max_le ?_ ?_
  · exact add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
  · rw [neg_add, ← mul_neg, ← mul_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

theorem affineBalances_admissible_convex (d : ℝ) :
    Convex ℝ (affineBalances U lam ∩ {ℓ | realSlack ℓ ≤ d}) :=
  (realSlack_convexOn (affineBalances_convex U lam)).convex_le d

variable [Fintype σ]

/-- On a unit ray the slack of its direction is strictly positive.
Otherwise the entire ray from a point of the original region would
remain in its bounding box. -/
private theorem slope_pos
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ B : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ B)
    (v : σ → ℝ) (hv : v ∈ Metric.sphere 0 1) : 0 < realSlack (U v) := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨B,hB⟩ := hbox
  rw [Metric.mem_sphere, dist_zero_right] at hv
  by_contra! hs
  have hdir (i : ι) : 0 ≤ U v i := by
    refine neg_nonpos.mp ((le_max_right 0 _).trans (le_trans ?_ hs))
    exact Finset.single_le_sum (f := fun j => max 0 (-U v j))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ i)
  let t := |B| + ‖p‖ + 1
  have ht : 0 ≤ t := add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) zero_le_one
  have hray (i : ι) : 0 ≤ U (p + t • v) i + (lam i : ℝ) := by
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_comm]
    exact add_nonneg (hp i) (mul_nonneg ht (hdir i))
  have hbound : ‖p + t • v‖ ≤ |B| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j =>
      (hB _ hray j).trans (le_abs_self B)
  have h := (norm_sub_le (p + t • v) p).trans (add_le_add_left hbound ‖p‖)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hv, mul_one] at h
  exact (lt_add_one _).not_ge h

private theorem normalized_mem {x : σ → ℝ} (h : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- The original bounded region also makes the residual label unique. -/
theorem affineBalances_injective
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ B : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ B) :
    Function.Injective U := by
  intro x y he
  apply sub_eq_zero.mp
  by_contra h
  have hp := slope_pos U lam hne hbox _ (normalized_mem h)
  rw [map_smul, map_sub, he, sub_self, smul_zero] at hp
  simp [realSlack] at hp

omit [Fintype σ] in
private theorem shift_budget (x : σ → ℝ) :
    realSlack (U x) ≤ realSlack (fun i => U x i + (lam i : ℝ)) + ∑ i, |(lam i : ℝ)| := by
  rw [realSlack, realSlack, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => max_le (add_nonneg (le_max_left _ _) (abs_nonneg _)) ?_
  linarith only [le_max_right 0 (-(U x i + (lam i : ℝ))), le_abs_self (lam i : ℝ)]

private theorem scaled_slack (x : σ → ℝ) :
    realSlack (U (‖x‖⁻¹ • x)) = realSlack (U x) / ‖x‖ := by
  have hdiv (a : ι → ℝ) : (∑ i, a i) / ‖x‖ = ∑ i, a i / ‖x‖ := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [map_smul, realSlack, realSlack, hdiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, ← neg_div,
    ← max_div_div_right (norm_nonneg _), zero_div]

/-- These are the real nonemptiness and boundedness hypotheses from
Theorem 2.1. Compactness holds for every finite real budget. -/
theorem affineBalances_compact (d : ℝ)
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ B : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ B) :
    IsCompact (affineBalances U lam ∩ {ℓ | realSlack ℓ ≤ d}) := by
  have hu := U.continuous_of_finiteDimensional
  obtain ⟨c,hc,hs⟩ := (isCompact_sphere (0 : σ → ℝ) 1).exists_forall_le'
    (realSlack_continuous.comp hu).continuousOn (slope_pos U lam hne hbox)
  let f := fun x i => U x i + (lam i : ℝ)
  have hf : Continuous f := hu.add continuous_const
  change IsCompact (range f ∩ {ℓ | realSlack ℓ ≤ d})
  rw [inter_comm, ← image_preimage_eq_inter_range]
  apply IsCompact.image _ hf
  let R := (d + ∑ i, |(lam i : ℝ)|) / c
  refine (isCompact_closedBall (0 : σ → ℝ) |R|).of_isClosed_subset
    ((isClosed_le realSlack_continuous continuous_const).preimage hf) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases h : x = 0
  · rw [h, norm_zero]
    exact abs_nonneg _
  have hx' := normalized_mem h
  have hb : c ≤ realSlack (U (‖x‖⁻¹ • x)) := hs _ hx'
  rw [scaled_slack, le_div_iff₀ (norm_pos_iff.mpr h), mul_comm] at hb
  exact le_trans ((le_div_iff₀ hc).mpr (hb.trans ((shift_budget U lam x).trans
    (add_le_add_left (show realSlack (f x) ≤ d from hx) _)))) (le_abs_self R)

/-- Perturb a feasible point one hyperplane at a time. At each step
strict slack and the previously avoided walls persist in a neighbourhood. -/
theorem affineBalances_regular {d : ℝ} (hd : 0 < d)
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hnormal : ∀ i, ∃ v, U v i ≠ 0) :
    ∃ ℓ ∈ affineBalances U lam, RegularLevel ℓ d := by
  classical
  let f := fun x i => U x i + (lam i : ℝ)
  have hf : Continuous f := U.continuous_of_finiteDimensional.add continuous_const
  have avoid (s : Finset ι) : ∃ x, realSlack (f x) < d ∧ ∀ j ∈ s, f x j ≠ 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨p,hp⟩ := hne
      have h0 : realSlack (f p) = 0 :=
        Finset.sum_eq_zero fun i _ => max_eq_left (neg_nonpos.mpr (hp i))
      exact ⟨p,h0.trans_lt hd, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert i s _ ih =>
      obtain ⟨x,hx,hs⟩ := ih
      by_cases hi : f x i = 0
      · obtain ⟨v,hv⟩ := hnormal i
        let g := fun t : ℝ => f (x + t • v)
        have hg : Continuous g := hf.comp (continuous_const.add (continuous_id.smul continuous_const))
        have hg0 : g 0 = f x := by simp [g]
        have ha : ∀ᶠ t in 𝓝 (0 : ℝ), realSlack (g t) < d :=
          (realSlack_continuous.comp hg).continuousAt.eventually
            (gt_mem_nhds (show realSlack (g 0) < d by rwa [hg0]))
        have hb : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j ∈ s, g t j ≠ 0 := by
          refine (eventually_all_finite s.finite_toSet).mpr fun j hj => ?_
          exact ((continuous_apply j).comp hg).continuousAt.eventually_ne
            (show g 0 j ≠ 0 by rw [hg0]; exact hs j hj)
        obtain ⟨t,⟨ht,hb'⟩,ht'⟩ := (((ha.and hb).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
        refine ⟨x + t • v, ht, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · change U (x + t • v) j + (lam j : ℝ) ≠ 0
          change U x j + (lam j : ℝ) = 0 at hi
          rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_comm,
            hi, zero_add]
          exact mul_ne_zero (ne_of_gt ht') hv
        · exact hb' j hj'
      · refine ⟨x,hx,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hi
        · exact hs j hj'
  obtain ⟨x,hx,hs⟩ := avoid Finset.univ
  exact ⟨f x, ⟨x,rfl⟩, hx, fun j => hs j (Finset.mem_univ _)⟩

end Cutting.Degeneration.Transport

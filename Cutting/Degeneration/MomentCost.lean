module

public import Cutting.Degeneration.TaggedMoment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A minimum on a closed fibre with a nonvanishing monomial

A fixed monomial with positive tag degree controls the possible loss
in the logarithmic term. On each cost sublevel the ordinary coordinates
are bounded by their quadratic contribution and the tag is bounded by
the exponential of the cost. Compact minimisation then applies even if
the whole fibre is unbounded.
-/

@[expose] public noncomputable section

open Set
namespace Cutting.Degeneration

variable {I : Type} [Fintype I] {x : Option I → ℂ}

def momentCost (x : Option I → ℂ) : ℝ :=
  Real.log ‖x none‖ + ∑ i : I, Complex.normSq (x (some i)) / 4

private theorem weighted_log_bound (m : ℕ) (z : ℂ) :
    (m : ℝ) * Real.log ‖z‖ ≤ Complex.normSq z / 8 + 2 * (m : ℝ) ^ 2 := by
  have hlog : Real.log ‖z‖ ≤ ‖z‖ := by
    rcases (norm_nonneg z).eq_or_lt with h | h
    · simp [← h]
    exact (Real.log_le_sub_one_of_pos h).trans (sub_le_self _ zero_le_one)
  refine (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)).trans ?_
  rw [Complex.normSq_eq_norm_sq]
  linarith only [sq_nonneg (‖z‖ - 4 * (m : ℝ))]

theorem tag_ne_of_monomial {n : Option I → ℕ} (hn : 0 < n none)
    (hx : (∏ i, x i ^ n i) ≠ 0) : x none ≠ 0 := by
  intro he
  exact Finset.prod_ne_zero_iff.mp hx none (Finset.mem_univ _)
    (by rw [he,zero_pow hn.ne'])

private theorem cost_bound {n : Option I → ℕ} (hn : 0 < n none)
    (hx : (∏ i, x i ^ n i) ≠ 0) {c : ℝ} (hc : momentCost x ≤ c) :
    (∑ i : I, Complex.normSq (x (some i))) ≤
      8 * ((n none : ℝ) * c - Real.log ‖∏ i, x i ^ n i‖ +
        ∑ i : I, 2 * (n (some i) : ℝ) ^ 2) := by
  have hlog : Real.log ‖∏ i, x i ^ n i‖ = ∑ i, (n i : ℝ) * Real.log ‖x i‖ := by
    rw [Complex.norm_prod,Real.log_prod
      (fun i hi => norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mp hx i hi))]
    simp only [norm_pow,Real.log_pow]
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => weighted_log_bound (n (some i)) (x (some i))
  rw [Finset.sum_add_distrib,← Finset.sum_div] at hsum
  have hs : 0 ≤ ∑ i : I, Complex.normSq (x (some i)) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hm : (1 : ℝ) ≤ n none := by exact_mod_cast Nat.one_le_of_lt hn
  rw [momentCost,← Finset.sum_div] at hc
  rw [hlog,Fintype.sum_option]
  linarith only [hsum,mul_nonneg (sub_nonneg.mpr hm) hs,
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (n none))]

private theorem tag_cost_bound {c : ℝ} (hx : x none ≠ 0) (hc : momentCost x ≤ c) :
    ‖x none‖ ≤ Real.exp c := by
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr hx)]
  exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Complex.normSq_nonneg _) (by norm_num))) hc

theorem momentCost_minimum (S : Set (Option I → ℂ)) (hne : S.Nonempty) (hcl : IsClosed S)
    (hb : ∃ n : Option I → ℕ, 0 < n none ∧ ∃ b : ℂ, b ≠ 0 ∧ ∀ x ∈ S, (∏ i, x i ^ n i) = b) :
    ∃ x ∈ S, x none ≠ 0 ∧ ∀ y ∈ S, momentCost x ≤ momentCost y := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨n,hn,b,hb,he⟩ := hb
  have hNZ (x : Option I → ℂ) (hx : x ∈ S) : x none ≠ 0 :=
    tag_ne_of_monomial hn ((he x hx).trans_ne hb)
  let C := momentCost p
  let B := 8 * ((n none : ℝ) * C - Real.log ‖b‖ + ∑ i : I, 2 * (n (some i) : ℝ) ^ 2)
  let R := max (Real.exp C) (Real.sqrt B)
  let T := Set.univ.pi fun _ : Option I => Metric.closedBall (0 : ℂ) R
  have hT : IsCompact T := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hkeep (x : Option I → ℂ) (hx : x ∈ S) (hc : momentCost x ≤ C) : x ∈ T := by
    intro j _
    rw [Metric.mem_closedBall,dist_zero_right]
    cases j with
    | none => exact (tag_cost_bound (hNZ x hx) hc).trans (le_max_left _ _)
    | some i =>
      have h := cost_bound hn ((he x hx).trans_ne hb) hc
      rw [he x hx] at h
      refine le_trans (Real.le_sqrt_of_sq_le ?_) (le_max_right _ _)
      rw [← Complex.normSq_eq_norm_sq]
      exact le_trans (Finset.single_le_sum (f := fun k => Complex.normSq (x (some k)))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)) h
  have hcont : ContinuousOn momentCost (T ∩ S) := by
    apply ContinuousOn.add
    · exact (continuous_apply none).norm.continuousOn.log fun x hx =>
        norm_ne_zero_iff.mpr (hNZ x hx.2)
    · exact (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_normSq.comp (continuous_apply (some i))).div_const 4).continuousOn
  obtain ⟨x,hx,hmin⟩ := (hT.inter_right hcl).exists_isMinOn ⟨p,hkeep p hp le_rfl,hp⟩ hcont
  refine ⟨x,hx.2,hNZ x hx.2,fun y hy => ?_⟩
  rcases le_total (momentCost y) C with h | h
  · exact hmin ⟨hkeep y hy h,hy⟩
  exact le_trans (hmin ⟨hkeep p hp le_rfl,hp⟩) h

end Cutting.Degeneration

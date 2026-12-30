module

public import Cutting.Degeneration.Cone
public import Cutting.Hypertoric.PolynomialBasis

/-!
# The simplex over a residual weight

Here S is the forced degree (slack) and D is the total budget md. We order
the coordinates of a weak composition as q, y, s₂, …, sₙ. Thus slot zero
is the axial variable, and the auxiliary exponent h is retained in the
polytope. All counts include the case in which the budget is insufficient.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric

/-- The lattice simplex with the q exponent omitted. -/
abbrev RetainedIndex (n S D : ℕ) := {k : Fin n → ℕ // S + ∑ j, k j ≤ D}

/-- The inverse inserts exactly the unspent degree in slot zero. -/
def dropQ (n S D : ℕ) : BasisIndex n S D ≃ RetainedIndex n S D where
  toFun t := ⟨fun i => t.val i.succ, by
    have ht := t.property
    rw [Fin.sum_univ_succ] at ht
    change S + ∑ i : Fin n, t.val i.succ ≤ D
    omega⟩
  invFun k := ⟨Fin.cons (D - (S + ∑ i, k.val i)) k.val, by
    have hk := k.property
    rw [Fin.sum_cons]
    omega⟩
  left_inv t := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht := t.property
      rw [Fin.sum_univ_succ] at ht
      simp only [Fin.cons_zero]
      omega
    · simp
  right_inv k := by
    apply Subtype.ext
    funext i
    simp

variable {n S D : ℕ}

@[simp] theorem dropQ_apply (t : BasisIndex n S D) (i : Fin n) :
    (dropQ n S D t).val i = t.val i.succ := rfl

@[simp] theorem dropQ_symm_zero (k : RetainedIndex n S D) :
    ((dropQ n S D).symm k).val 0 = D - (S + ∑ i, k.val i) := rfl

@[simp] theorem dropQ_symm_succ (k : RetainedIndex n S D) (i : Fin n) :
    ((dropQ n S D).symm k).val i.succ = k.val i := by
  rw [← dropQ_apply, Equiv.apply_symm_apply]

theorem card_retainedIndex (n S D : ℕ) :
    Nat.card (RetainedIndex n S D) = if S ≤ D then (D - S + n).choose n else 0 := by
  rw [← Nat.card_congr (dropQ n S D), card_basisIndex]

/-- Fix the auxiliary exponent h when the rank is r + 1. -/
abbrev FixedAuxIndex (r S D h : ℕ) := {t : BasisIndex (r + 1) S D // t.val 1 = h}

/-- Remove y and charge its exact power against the original budget. -/
def fixedAuxEquiv (r S D h : ℕ) :
    FixedAuxIndex r S D h ≃ BasisIndex r (S + h) D where
  toFun t := ⟨Fin.cons (t.val.val 0) (fun i : Fin r => t.val.val i.succ.succ), by
    have ht := t.val.property
    have hy : t.val.val (Fin.succ (0 : Fin (r + 1))) = h := t.property
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hy] at ht
    rw [Fin.sum_cons]
    omega⟩
  invFun k := ⟨⟨Fin.cons (k.val 0) (Fin.cons h (fun i : Fin r => k.val i.succ)), by
    have hk := k.property
    rw [Fin.sum_univ_succ] at hk
    rw [Fin.sum_cons, Fin.sum_cons]
    omega⟩, rfl⟩
  left_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun l => ?_) j
    · exact t.property.symm
    · simp
  right_inv k := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp

/-- The coefficient at a specified auxiliary exponent, including rank one. -/
theorem card_fixedAuxIndex (r S D h : ℕ) :
    Nat.card (FixedAuxIndex r S D h) =
      if S + h ≤ D then (D - S - h + r).choose r else 0 := by
  rw [Nat.card_congr (fixedAuxEquiv r S D h), card_basisIndex, Nat.sub_sub]

end Cutting.Degeneration

module

public import Cutting.Degeneration.MomentSupport
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Laurent coordinates from an active splitting of the weights

Rows include the negative character in the tag column. On the ordinary
columns the active coordinates give an integral splitting B. Subtracting
the corresponding weight from a coordinate produces a weight-zero
Laurent monomial. Its only possible poles lie on the active coordinates.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration

variable {I J : Type} [Fintype I] [Fintype J]
variable {W : J → Option I → ℤ}

def ActiveDual (W : J → Option I → ℤ) (p : Option I → ℂ) (B : J → I → ℤ) : Prop :=
  (∀ j i, p (some i) = 0 → B j i = 0) ∧
  ∀ k i, ∑ j, W j (some i) * (∑ l, B j l * W k (some l)) = W k (some i)

variable {p : Option I → ℂ} {B : J → I → ℤ}

def offset (W : J → Option I → ℤ) (B : J → I → ℤ) (i l : Option I) : ℤ :=
  -∑ j, W j i * l.elim 0 (B j)

omit [Fintype I] in
theorem offset_tag (W : J → Option I → ℤ) (B : J → I → ℤ) (i : Option I) :
    offset W B i none = 0 := by simp [offset]

theorem ActiveDual.support (h : ActiveDual W p B) (i l : Option I) (hl : p l = 0) :
    offset W B i l = 0 := by
  cases l with
  | none => exact offset_tag _ _ _
  | some l => simp [offset,h.1 _ l hl]

theorem ActiveDual.weight (h : ActiveDual W p B) (k : J) (i : I) :
    ∑ l, W k l * offset W B (some i) l = -W k (some i) := by
  simp only [Fintype.sum_option,offset_tag,mul_zero,zero_add]
  simp only [offset,Option.elim_some,mul_neg,Finset.sum_neg_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply congrArg Neg.neg
  refine Eq.trans ?_ (h.2 k i)
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem offset_neutral {v : Option I → ℕ} (B : J → I → ℤ) (hv : Neutral W v) (l : Option I) :
    ∑ i, offset W B i l * (v i : ℤ) = 0 := by
  simp only [offset,neg_mul,Finset.sum_neg_distrib,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_right_comm (W _ _) (l.elim 0 (B _))]
  simp only [← Finset.sum_mul,hv _,zero_mul,Finset.sum_const_zero,neg_zero]

def avoidZero (z : ℂ) := if z = 0 then (1 : ℂ) else z

theorem avoidZero_ne (z : ℂ) : avoidZero z ≠ 0 := by
  simp [avoidZero]
  split <;> simp_all

def adjust (W : J → Option I → ℤ) (B : J → I → ℤ) (p q : Option I → ℂ) (i : Option I) : ℂ :=
  q i * ∏ l, (avoidZero (q l) / avoidZero (p l)) ^ offset W B i l

theorem adjust_self (W : J → Option I → ℤ) (B : J → I → ℤ) (p : Option I → ℂ) :
    adjust W B p p = p := by
  funext i
  simp [adjust,div_self (avoidZero_ne _)]

theorem adjust_tag (W : J → Option I → ℤ) (B : J → I → ℤ) (p q : Option I → ℂ)
    (h : q none ≠ 0) : adjust W B p q none ≠ 0 :=
  mul_ne_zero h (Finset.prod_ne_zero_iff.mpr fun _ _ =>
    zpow_ne_zero _ (div_ne_zero (avoidZero_ne _) (avoidZero_ne _)))

theorem zpow_sum_ne {α : Type} (z : ℂ) (hz : z ≠ 0) (v : α → ℤ) (s : Finset α) :
    z ^ (∑ i ∈ s, v i) = ∏ i ∈ s, z ^ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi,zpow_add₀ hz,ih]

theorem adjust_same (W : J → Option I → ℤ) (B : J → I → ℤ) (p q : Option I → ℂ) :
    SameMonomials W q (adjust W B p q) := by
  intro v hv
  simp only [adjust,mul_pow,Finset.prod_mul_distrib,← Finset.prod_pow]
  conv_rhs => rhs; rw [Finset.prod_comm]
  have h (l) : ∏ i, ((avoidZero (q l) / avoidZero (p l)) ^ offset W B i l) ^ v i = 1 := by
    let z := avoidZero (q l) / avoidZero (p l)
    have hz := div_ne_zero (avoidZero_ne (q l)) (avoidZero_ne (p l))
    have he (i) : (z ^ offset W B i l) ^ v i = z ^ (offset W B i l * (v i : ℤ)) := by
      rw [zpow_mul,zpow_natCast]
    change ∏ i, (z ^ offset W B i l) ^ v i = 1
    simp only [he,← zpow_sum_ne z hz,offset_neutral B hv,zpow_zero]
  simp only [h,Finset.prod_const_one,mul_one]

end Cutting.Degeneration

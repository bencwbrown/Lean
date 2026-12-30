module

public import Cutting.Degeneration.Slices
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The full label count for the cut of T*ℙ²

Part II, Example 6.8. In degree m the lift is multiplied by m, as is the
cut budget. To count the whole slice of the cone without enumerating a box,
write each exponent difference as the difference of two weak compositions.
Their common powers recover the three simplex coordinates.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.ProjectivePlane

open Cutting.Hypertoric

/-- Coordinate forms for the three rays (1,0), (0,1) and (-1,-1). -/
def normals : (ℤ × ℤ) →+ (Fin 3 → ℤ) where
  toFun x := ![x.1, x.2, -(x.1 + x.2)]
  map_zero' := by funext i; fin_cases i <;> simp
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp
    omega

def lift (a : ℕ) : Fin 3 → ℤ := ![0, 0, a]

def forms (a : ℕ) (x : ℤ × ℤ) : Fin 3 → ℤ :=
  ![x.1, x.2, (a : ℤ) - (x.1 + x.2)]

theorem weight_eq (m a : ℕ) (x : ℤ × ℤ) :
    labelWeight normals (lift a) m x = forms (m * a) x := by
  funext i
  fin_cases i <;> simp [labelWeight, normals, lift, forms, sub_eq_add_neg]

theorem slack_forms (a : ℕ) (x : ℤ × ℤ) :
    slack (forms a x) =
      (-x.1).toNat + (-x.2).toNat + (x.1 + x.2 - a).toNat := by
  rw [slack, Fin.sum_univ_three]
  simp [forms, neg_sub]

/-- The closed hexagon in residual weight space, including its boundary. -/
theorem support_iff (a d : ℕ) (x : ℤ × ℤ) :
    slack (forms a x) ≤ d ↔
      -(d : ℤ) ≤ x.1 ∧ x.1 ≤ (a : ℤ) + d ∧
      -(d : ℤ) ≤ x.2 ∧ x.2 ≤ (a : ℤ) + d ∧
      -(d : ℤ) ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ (a : ℤ) + d := by
  rw [slack_forms]
  omega

/-- The projected support has all the indicated lattice points, with no
integrality obstruction along any facet. -/
theorem has_label_iff (a d m : ℕ) (x : ℤ × ℤ) :
    (∃ k : Fin 2 → ℕ, natLabel m x k ∈ labelCone normals (lift a) d 2) ↔
      slack (forms (m * a) x) ≤ m * d := by
  simp only [natLabel_mem_labelCone, weight_eq]
  constructor
  · rintro ⟨k, hk⟩
    exact (Nat.le_add_right _ _).trans hk
  · intro h
    exact ⟨0, by simpa using h⟩

private theorem positive_sum (a : ℕ) (x : ℤ × ℤ) :
    (∑ i, (forms a x i).toNat) = a + slack (forms a x) := by
  rw [slack_forms, Fin.sum_univ_three]
  simp [forms]
  omega

/-- Full compositions, before forgetting the exponent of q. -/
abbrev Full (a d : ℕ) :=
  {p : (ℤ × ℤ) × (Fin 3 → ℕ) // slack (forms a p.1) + ∑ i, p.2 i = d}

def point (A B : Fin 3 → ℕ) : ℤ × ℤ :=
  ((A 0 : ℤ) - B 0, (A 1 : ℤ) - B 1)

private theorem difference_at {a d : ℕ} (A : BasisIndex 2 0 (a + d))
    (B : BasisIndex 2 0 d) (i : Fin 3) :
    (A.val i : ℤ) - B.val i = forms a (point A.val B.val) i := by
  have hA := A.property
  have hB := B.property
  rw [Fin.sum_univ_three] at hA hB
  fin_cases i <;> simp [point, forms]
  omega

/-- The two composition sizes are a + d and d. Their difference remembers
the residual weight, and the coordinatewise minimum recovers the indices. -/
def pairEquiv (a d : ℕ) : Full a d ≃ BasisIndex 2 0 (a + d) × BasisIndex 2 0 d where
  toFun p :=
    (⟨fun i => (forms a p.val.1 i).toNat + p.val.2 i, by
      rw [zero_add, Finset.sum_add_distrib, positive_sum, add_assoc, p.property]⟩,
     ⟨fun i => (-forms a p.val.1 i).toNat + p.val.2 i, by
      rw [zero_add, Finset.sum_add_distrib]
      exact p.property⟩)
  invFun u :=
    ⟨(point u.1.val u.2.val, fun i => min (u.1.val i) (u.2.val i)), by
      have h := u.2.property
      rw [zero_add] at h
      rw [slack, ← Finset.sum_add_distrib]
      refine Eq.trans ?_ h
      exact Finset.sum_congr rfl fun i _ => (split_exponents (difference_at u.1 u.2 i)).2.symm⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext <;> simp [point, forms]
    · funext i
      change min ((forms a p.val.1 i).toNat + p.val.2 i)
        ((-forms a p.val.1 i).toNat + p.val.2 i) = p.val.2 i
      omega
  right_inv u := by
    apply Prod.ext
    · exact Subtype.ext (funext fun i => (split_exponents (difference_at u.1 u.2 i)).1.symm)
    · exact Subtype.ext (funext fun i => (split_exponents (difference_at u.1 u.2 i)).2.symm)

/-- All labels in tensor degree m, with base twist a and cut level d. -/
abbrev Slice (a d m : ℕ) :=
  {p : (ℤ × ℤ) × (Fin 2 → ℕ) // natLabel m p.1 p.2 ∈ labelCone normals (lift a) d 2}

/-- Restore q over every residual weight, without assuming that the weight
lies in the open hexagon or that its residual level is regular. -/
def sliceEquiv (a d m : ℕ) : Slice a d m ≃ Full (m * a) (m * d) := by
  let B := fun x => slack (forms (m * a) x)
  let e : Slice a d m ≃ Σ x, RetainedIndex 2 (B x) (m * d) :=
    { toFun := fun p => ⟨p.val.1, p.val.2, by
        have h := p.property
        rw [natLabel_mem_labelCone, weight_eq] at h
        exact h⟩
      invFun := fun p => ⟨(p.1, p.2.val), by
        rw [natLabel_mem_labelCone, weight_eq]
        exact p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : (Σ x, BasisIndex 2 (B x) (m * d)) ≃ Full (m * a) (m * d) :=
    { toFun := fun p => ⟨(p.1, p.2.val), p.2.property⟩
      invFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans ((Equiv.sigmaCongrRight fun x => (dropQ 2 (B x) (m * d)).symm).trans f)

theorem card_slice (a d m : ℕ) :
    Nat.card (Slice a d m) = (m * a + m * d + 2).choose 2 * (m * d + 2).choose 2 := by
  rw [Nat.card_congr ((sliceEquiv a d m).trans (pairEquiv _ _)), Nat.card_prod,
    card_basisIndex, card_basisIndex]
  simp

theorem card_first_slice : Nat.card (Slice 1 1 1) = 18 := by
  rw [card_slice]
  decide

end Cutting.Degeneration.ProjectivePlane

module

public import Cutting.Hypertoric.Degree
public import Cutting.Hypertoric.Multiplicity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

/-!
# The A₂ resolution (Part II, Example 6.7)

The normals are 1, −1, −1 and the lift is (0, m₁, m₂). We work with
integer weights, so we can test the outer endpoint without rounding it.
-/

@[expose] public section

namespace Cutting.Hypertoric.A2

def forms (m₁ m₂ : ℕ) (x : ℤ) : Fin 3 → ℤ :=
  ![x, (m₁ : ℤ) - x, (m₂ : ℤ) - x]

theorem slack_forms (m₁ m₂ : ℕ) (x : ℤ) :
    slack (forms m₁ m₂ x) = (-x).toNat + (x - m₁).toNat + (x - m₂).toNat := by
  rw [slack, Fin.sum_univ_three]
  simp [forms, neg_sub]

/-- Both chambers and the critical level in one formula. The active upper
bound changes when d crosses m₂ − m₁. -/
theorem support_iff {m₁ m₂ : ℕ} (h : m₁ < m₂) (x : ℤ) (d : ℕ) :
    slack (forms m₁ m₂ x) ≤ d ↔
      -(d : ℤ) ≤ x ∧ x ≤ (m₁ : ℤ) + d ∧ 2 * x ≤ (m₁ : ℤ) + m₂ + d := by
  rw [slack_forms]
  omega

/-- With d = m₂ − m₁ + e and x = m₂ + j the final coefficient in Example 6.7
follows from the rank-one basis count. This holds also for e = 0 and j = 0. -/
theorem outer_card {m₁ m₂ : ℕ} (h : m₁ < m₂) (e j : ℕ) :
    Nat.card (BasisIndex 1 (slack (forms m₁ m₂ ((m₂ : ℤ) + j))) (m₂ - m₁ + e)) =
      if j ≤ e / 2 then e + 1 - 2 * j else 0 := by
  rw [card_basisIndex, slack_forms, Nat.choose_one_right]
  split <;> split <;> omega

end Cutting.Hypertoric.A2

module

import Cutting

/-! Small checks to try in the editor. All of these run in the default build. -/

open Cutting Cutting.Hypertoric

-- At the threshold w = md both signs require exponent zero.
example (m : ℕ) (d : ℤ) (l : ℕ) : shifted m d (m * d) + l = 0 ↔ l = 0 := by
  simp [positive_cut_iff]

example (m : ℕ) (d : ℤ) (l : ℕ) : shifted m d (m * d) - l = 0 ↔ l = 0 := by
  simp [negative_cut_iff]

-- u³ v² = u (uv)², while a weight of zero contributes no common pair.
example : TwoCut.overlap 3 (-2) = 2 := by decide
example (q : ℤ) : TwoCut.overlap q 0 = 0 := by
  unfold TwoCut.overlap
  omega

-- Example 6.7 with m₁ = 1, m₂ = 3, x = 2. The monomial is z₁² w₂ z₃.
example : HasWeight (A2.forms 1 3 2) ![2, 0, 1] ![0, 1, 0] := by
  unfold HasWeight
  decide

example : slack (A2.forms 1 3 2) = 1 := by
  rw [A2.slack_forms]
  decide

-- At degrees 0, 1 and 3 the basis in (39) has 0, 1 and 3 indices.
example : Nat.card (BasisIndex 1 (slack (A2.forms 1 3 2)) 0) = 0 := by
  rw [card_basisIndex, A2.slack_forms]
  decide

example : Nat.card (BasisIndex 1 (slack (A2.forms 1 3 2)) 1) = 1 := by
  rw [card_basisIndex, A2.slack_forms]
  decide

example : Nat.card (BasisIndex 1 (slack (A2.forms 1 3 2)) 3) = 3 := by
  rw [card_basisIndex, A2.slack_forms]
  decide

-- At degree 3 the right endpoint is 7/2. The last lattice weight is 3.
example (x : ℤ) : slack (A2.forms 1 3 x) ≤ 3 ↔ -3 ≤ x ∧ x ≤ 3 := by
  rw [A2.support_iff (by decide)]
  omega

-- The same weight x = 2 in the six-variable quotient. Its dimension is d
-- for every level, including d = 0 and the critical level d = 2.
example (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K (filteredWeight (momentIdeal (A2.momentRows K))
      (A2.lift + A2.π 2) d) = d := by
  have h : slack (A2.forms 1 3 2) = 1 := by rw [A2.slack_forms]; decide
  rw [finrank_filteredWeight (A2.momentRows_independent K) (n := 1) (by decide),
    A2.lift_add_pi, h, Nat.choose_one_right]
  split <;> omega

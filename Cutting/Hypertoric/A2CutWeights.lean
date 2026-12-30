module

public import Cutting.Hypertoric.A2Cut
public import Cutting.Hypertoric.CutBasis
import Mathlib.Tactic.FinCases

/-!
# Individual residual weights in the level-three A₂ cut

In Example 6.7 the lift (0, 1, 3) gives slack one at x = 2. Distributing
the remaining degree two between q and y gives three sections. We exhibit
these sections as a basis of the actual residual eigenspace on the cut.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric.A2

private theorem slack_two : slack (lift + π 2) = 1 := by
  rw [lift_add_pi, slack_forms]
  decide

/-- At x = 2 we can index by the exponent of the single complementary form q. -/
def weightTwoIndex : Fin 3 ≃ BasisIndex 1 (slack (lift + π 2)) 3 where
  toFun k := ⟨![2 - k.val, k.val], by
    rw [slack_two, Fin.sum_univ_two]
    change 1 + (2 - k.val + k.val) = 3
    omega⟩
  invFun t := ⟨t.val 1, by
    have h := t.property
    have hs := slack_two
    rw [Fin.sum_univ_two] at h
    omega⟩
  left_inv _ := rfl
  right_inv t := by
    have h := t.property
    have hs := slack_two
    rw [Fin.sum_univ_two] at h
    apply Subtype.ext
    funext i
    fin_cases i
    · change 2 - t.val 1 = t.val 0
      omega
    · rfl

variable (K : Type*) [Field K] [CharZero K]

attribute [local instance] fibre_isPrime

local notation "J" => momentIdeal (momentRows K)
local notation "U" => semistableOpen (momentIdeal (momentRows K)) iota lift
local notation "W" => cutResidualWeight (momentRows K) iota lift 3 π

/-- Natural subtraction gives zero as soon as the slack exceeds three. -/
theorem finrank_cutResidualWeight_level_three (x : ℤ) :
    Module.finrank K (W x) = 4 - ((-x).toNat + (x - 1).toNat + (x - 3).toNat) := by
  rw [finrank_cutResidualWeight (momentRows K) iota lift 3 π (momentRows_independent K)
    (n := 1) (by decide) (separatesWeights_pi K (Fin 2)) range_pi_eq_ker x,
    lift_add_pi, slack_forms, Nat.choose_one_right]
  split <;> omega

/-- The seven nonzero multiplicities, with the exact vanishing range. -/
theorem cutMultiplicities_level_three :
    let m := fun x => Module.finrank K (W x)
    m (-3) = 1 ∧ m (-2) = 2 ∧ m (-1) = 3 ∧ m 0 = 4 ∧
      m 1 = 4 ∧ m 2 = 3 ∧ m 3 = 2 ∧ ∀ x, m x = 0 ↔ x < -3 ∨ 3 < x := by
  dsimp only
  simp only [finrank_cutResidualWeight_level_three]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro x
  omega

/-- The eigenspace itself vanishes exactly outside the seven integer weights. -/
theorem cutResidualWeight_eq_bot_level_three (x : ℤ) :
    W x = ⊥ ↔ x < -3 ∨ 3 < x := by
  rw [cutResidualWeight_eq_bot_iff (momentRows K) iota lift 3 π (momentRows_independent K)
    (n := 1) (by decide) (separatesWeights_pi K (Fin 2)) range_pi_eq_ker x,
    lift_add_pi, slack_forms]
  omega

/-- The basis of the weight-two cut sections, ordered by increasing q exponent. -/
def cutBasis_weight_two : Module.Basis (Fin 3) K (W 2) :=
  (cutResidualBasis (momentRows K) iota lift 3 π (momentRows_independent K)
    (n := 1) (by decide) (separatesWeights_pi K (Fin 2)) range_pi_eq_ker 2).reindex
    weightTwoIndex.symm

/-- In the chosen frame the three restricted sections are p₂ y², p₂ q y and p₂ q². -/
theorem cutBasis_weight_two_apply (k : Fin 3) :
    (cutBasis_weight_two K k).val.val = cutRestrict J iota lift 3
      (cylinderPull U (restrictFibre J iota lift
        (chartMonomial J (lift + π 2) *
          qClass (momentRows_independent K) (n := 1) (by decide) 0 ^ k.val)) *
        auxiliaryY (momentRows K) iota lift ^ (2 - k.val)) := by
  rw [cutBasis_weight_two, Module.Basis.reindex_apply, Equiv.symm_symm,
    cutResidualBasis_apply, Fin.prod_univ_one]
  rfl

/-- All three have torus weight two. Their fibre-rotation weights are 1, 2, 3. -/
theorem cutBasis_weight_two_rotation (k : Fin 3) (c : Kˣ) :
    residualRotationCutPull (momentRows K) iota lift 3 c (cutBasis_weight_two K k).val.val =
      ((c : K) ^ (1 + k.val)) • (cutBasis_weight_two K k).val.val := by
  have h : 3 - (weightTwoIndex k).val 0 = 1 + k.val := by
    change 3 - (2 - k.val) = 1 + k.val
    omega
  rw [cutBasis_weight_two, Module.Basis.reindex_apply, Equiv.symm_symm,
    cutResidualBasis_rotation, h]

end Cutting.Hypertoric.A2

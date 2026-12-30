module

public import Cutting.Hypertoric.A2
public import Cutting.Hypertoric.ResidualWeights
import Mathlib.Tactic.FinCases

/-!
# The A₂ quotient at level three (Part II, Example 6.7)

For the lift (0, 1, 3) the reducing character is (1, 3). The two moment
equations are h₁ + h₂ = h₁ + h₃ = 0. We compute the dimension in the
quotient of the original six-variable polynomial ring.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric.A2

def π : ℤ →+ (Fin 3 → ℤ) where
  toFun x := ![x, -x, -x]
  map_zero' := by funext i; fin_cases i <;> simp
  map_add' := by intros; funext i; fin_cases i <;> simp <;> omega

def iota : (Fin 3 → ℤ) →+ (Fin 2 → ℤ) where
  toFun t j := t 0 + t j.succ
  map_zero' := by funext j; simp
  map_add' := by intros; funext j; simp only [Pi.add_apply]; omega

theorem pi_injective : Function.Injective π := by
  intro x y h
  exact congrFun h 0

theorem range_pi_eq_ker : π.range = iota.ker := by
  ext t
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    funext j
    fin_cases j <;> simp [iota, π]
  · intro h
    have h₁ : t 0 + t 1 = 0 := congrFun h 0
    have h₂ : t 0 + t 2 = 0 := congrFun h 1
    refine ⟨t 0, ?_⟩
    funext j
    fin_cases j <;> simp [π] <;> omega

def lift : Fin 3 → ℤ := ![0, 1, 3]

theorem lift_add_pi (x : ℤ) : lift + π x = forms 1 3 x := by
  funext i
  fin_cases i <;> simp [lift, π, forms, sub_eq_add_neg]

private def weights : Finset ℤ := {-3, -2, -1, 0, 1, 2, 3}

private theorem mem_weights (x : ℤ) : x ∈ weights ↔ slack (lift + π x) ≤ 3 := by
  rw [lift_add_pi, support_iff (by decide)]
  simp only [weights, Finset.mem_insert, Finset.mem_singleton]
  omega

variable (K : Type*) [Field K]

def momentRows (j : Fin 2) : Fin 3 →₀ K :=
  Finsupp.single 0 1 + Finsupp.single j.succ 1

theorem momentRows_independent : LinearIndependent K (momentRows K) := by
  apply independent_of_moment_surjective
  intro y
  refine ⟨Fin.cons (0 : K) y, ?_⟩
  funext j
  simp [momentLinearMap_apply, momentRows]

/-- The seven residual weights have multiplicities 1, 2, 3, 4, 4, 3, 2. -/
theorem finrank_level_three :
    Module.finrank K (filteredSemiInvariant (momentIdeal (momentRows K)) iota lift 3) = 19 := by
  have hs : {x | slack (lift + π x) ≤ 3}.Finite := Set.Finite.ofFinset weights mem_weights
  have he : hs.toFinset = weights := by
    ext x
    exact hs.mem_toFinset.trans (mem_weights x).symm
  rw [finrank_filteredSemiInvariant π iota pi_injective range_pi_eq_ker lift 3
    (momentRows_independent K) (n := 1) (by decide) hs, he]
  simp only [lift_add_pi, slack_forms, Nat.choose_one_right, weights]
  decide

end Cutting.Hypertoric.A2

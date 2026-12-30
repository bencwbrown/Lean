module

public import Cutting.Hypertoric.A2Quotient
public import Cutting.Hypertoric.ReducedFibre
public import Cutting.Hypertoric.PositiveRay
import Mathlib.Tactic.FinCases

/-!
# The A₂ example on the semistable open

For the lift (0, 1, 3) we apply Proposition 5.1 to Example 6.7 in Part II.
The tensor power is one. It is the bound on fibre-rotation degree that is
three. The nineteen independent polynomial classes in the filtered quotient
give nineteen independent regular sections in the quotient presentation.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric.A2

open MvPolynomial

variable (K : Type*) [Field K]

/-- The three labelled normals, viewed over the coefficient field. -/
def normals : Fin 3 → K := ![1, -1, -1]

theorem X_notMem (i : Fin 3) : X i ∉ momentIdeal (momentRows K) := by
  refine X_notMem_momentIdeal_of_normals (normals K) ?_ ?_ i
  · intro j
    fin_cases j <;> simp [momentRows, normals]
  · intro k
    fin_cases k <;> simp [normals]

/-- The two equations define an integral zero fibre. -/
theorem fibre_isPrime : (extendedIdeal (momentIdeal (momentRows K))).IsPrime :=
  extended_momentIdeal_isPrime (momentRows_independent K) (n := 1) (by decide) (X_notMem K)

/-- In coordinates the equations are h₁ + h₂ = h₁ + h₃ = 0. -/
theorem fibre_vanishingIdeal [IsAlgClosed K] :
    vanishingIdeal K {x : Fin 3 ⊕ Fin 3 → K |
      x (.inl 0) * x (.inr 0) + x (.inl 1) * x (.inr 1) = 0 ∧
      x (.inl 0) * x (.inr 0) + x (.inl 2) * x (.inr 2) = 0} =
        extendedIdeal (momentIdeal (momentRows K)) := by
  refine Eq.trans ?_ (moment_vanishingIdeal (momentRows_independent K)
    (n := 1) (by decide) (X_notMem K))
  apply congrArg (vanishingIdeal K)
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h₁, h₂⟩
    funext j
    fin_cases j
    · simpa [momentLinearMap_apply, momentRows] using h₁
    · simpa [momentLinearMap_apply, momentRows] using h₂
  · intro h
    constructor
    · simpa [momentLinearMap_apply, momentRows] using congrFun h 0
    · simpa [momentLinearMap_apply, momentRows] using congrFun h 1

local notation "J" => momentIdeal (momentRows K)

theorem levelThree_le : filteredSemiInvariant J iota lift 3 ≤
    semiInvariant J iota (1 • iota lift) := by
  rw [one_smul]
  refine Submodule.map_mono (restrictSupport_mono K ?_)
  exact fun _ h => h.1

variable [CharZero K]

attribute [local instance] fibre_isPrime

/-- Restriction to the semistable open on the degree-at-most-three subspace. -/
def levelThreeRestriction : filteredSemiInvariant J iota lift 3 →ₗ[K]
    descentSections J iota lift 1 :=
  (restrictionEquiv J iota lift (separatesWeights_pi K (Fin 2)) 1).toLinearMap.comp
    (Submodule.inclusion (levelThree_le K))

theorem levelThreeRestriction_apply (p : filteredSemiInvariant J iota lift 3) :
    (levelThreeRestriction K p).val = restrictFibre J iota lift p.val := rfl

theorem levelThreeRestriction_injective : Function.Injective (levelThreeRestriction K) :=
  (restrictionEquiv J iota lift (separatesWeights_pi K (Fin 2)) 1).injective.comp
    (Submodule.inclusion_injective (levelThree_le K))

/-- The subspace of sections obtained by restricting the filtered classes. -/
def levelThreeSections : Submodule K (descentSections J iota lift 1) :=
  LinearMap.range (levelThreeRestriction K)

theorem mem_levelThreeSections_iff (s : descentSections J iota lift 1) :
    s ∈ levelThreeSections K ↔
      ∃ p ∈ filteredSemiInvariant J iota lift 3, restrictFibre J iota lift p = s.val := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, p.property, rfl⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨⟨p, hp⟩, Subtype.ext h⟩

theorem finrank_levelThreeSections : Module.finrank K (levelThreeSections K) = 19 :=
  (LinearEquiv.ofInjective (levelThreeRestriction K)
    (levelThreeRestriction_injective K)).finrank_eq.symm.trans (finrank_level_three K)

end Cutting.Hypertoric.A2

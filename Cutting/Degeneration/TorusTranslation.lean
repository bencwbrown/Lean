module

public import Cutting.Degeneration.TorusAction
public import Cutting.Degeneration.TorusChart

/-!
# Translation on the torus chart

The diagonal map changes the chosen denominator by a scalar unit. We
evaluate the resulting homogeneous fractions in the character algebra.
The same unit that multiplies the denominator is cancelled from the
numerator, leaving precisely the action on the difference character.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open HomogeneousLocalization AddMonoidAlgebra

variable {ι M : Type} [AddCommGroup M] (K : Type) [CommRing K]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℤ) (n : ℕ)
  (χ : (M × (Fin n → ℤ)) →+ Additive Kˣ) (p : labelCone L lam d n)

/-- The transformed denominator still becomes a unit on the torus. -/
theorem torusMap_action_unit :
    IsUnit (torusMap L lam d n K
      ((coneAction K L lam d n χ).toGradedRingHom (single p 1))) := by
  change IsUnit (torusMap L lam d n K (coneAction K L lam d n χ (single p 1)))
  rw [torusMap_coneAction]
  exact (torusMap_unit L lam d n K p).map (diagonalAction χ)

/-- On homogeneous fractions, evaluation intertwines the induced graded
map with translation. The denominator may be any monomial. -/
theorem away_coneAction (x : Away (coneGrade L lam d n K) (single p 1)) :
    awayLiftHom (coneGrade L lam d n K) (torusMap L lam d n K)
      (torusMap_action_unit K L lam d n χ p)
      (Away.map (coneAction K L lam d n χ).toGradedRingHom (single p 1) x) =
    diagonalAction χ (awayLiftHom (coneGrade L lam d n K) (torusMap L lam d n K)
      (torusMap_unit L lam d n K p) x) := by
  obtain ⟨r, u, hu, rfl⟩ := Away.mk_surjective _ (monomial_mem_coneGrade L lam d n K p) x
  apply ((torusMap_action_unit K L lam d n χ p).pow r).mul_right_cancel
  rw [Away.map_mk, awayLiftHom_mk]
  change torusMap L lam d n K (coneAction K L lam d n χ u) =
    _ * torusMap L lam d n K (coneAction K L lam d n χ (single p 1)) ^ r
  rw [torusMap_coneAction, torusMap_coneAction, ← map_pow, ← map_mul, awayLiftHom_mk]

variable [Fintype ι]

/-- On the chart of a strict label every character has a unique fraction
class. The induced map multiplies the character z by the unit χ(z). -/
theorem torusChart_action_single (hp : StrictLabel L lam d n p) (z : M × (Fin n → ℤ)) (c : K) :
    ∃! x : Away (coneGrade L lam d n K) (single p 1),
      awayLiftHom (coneGrade L lam d n K) (torusMap L lam d n K)
        (torusMap_unit L lam d n K p) x = single z c ∧
      awayLiftHom (coneGrade L lam d n K) (torusMap L lam d n K)
        (torusMap_action_unit K L lam d n χ p)
        (Away.map (coneAction K L lam d n χ).toGradedRingHom (single p 1) x) =
        single z (c * ((χ z).toMul : K)) := by
  obtain ⟨x, hx⟩ := torusLift_surjective K L lam d n (coneGrade L lam d n K)
    (mem_coneGrade L lam d n K) p hp (single z c)
  refine ⟨x, ⟨hx, ?_⟩, ?_⟩
  · rw [away_coneAction, hx, diagonalAction_single]
  · intro y hy
    exact awayLiftHom_injective (coneGrade L lam d n K) (torusMap L lam d n K)
      (torusMap_unit L lam d n K p)
      (torusMap_injOn L lam d n K (coneGrade L lam d n K) (mem_coneGrade L lam d n K))
      (hy.1.trans hx.symm)

end Cutting.Degeneration

module

public import Cutting.Degeneration.FamilyVelocity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# A velocity on the positive fibres

Vary just one factor in each pair. Then the quadratic term in every
product vanishes, so a solution of the linearised equations gives an
actual affine line in the family. This works even at a vanishing pair.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem scaled_velocity {L : Axis κ →L[ℂ] (ι → ℂ)} {p : Ambient ι κ}
    {t : ℝ} {q u : ℂ} {s : κ → ℂ} {Z W : ι → ℂ}
    (ht : p.1 = (t : ℂ)) (hU : p.2.2.2.1 = (1 - (t : ℂ)) • s)
    (hp : products p = L (q, (t : ℂ) • s)) (h0 : ∀ i, Z i * W i = 0)
    (hZ : ∀ i, Z i * p.2.2.1 i + p.2.1 i * W i = L (u, (Real.sqrt t : ℂ) • s) i) :
    FamilyVelocity L p ((Real.sqrt t : ℂ), Z, W, -((Real.sqrt t : ℂ) • s), 0) := by
  let V : Ambient ι κ := ((Real.sqrt t : ℂ), Z, W, -((Real.sqrt t : ℂ) • s), 0)
  refine ⟨fun h : ℝ => p + h • V, by simp, ?_, ?_⟩
  · simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add p)
  refine Eventually.of_forall fun h => ?_
  refine ⟨(q, (t : ℂ) • s) + (h : ℂ) • (u, (Real.sqrt t : ℂ) • s), ?_, ?_⟩
  · rw [map_add, map_smul, ← hp]
    funext i
    change (p.2.1 i + h • Z i) * (p.2.2.1 i + h • W i) =
      p.2.1 i * p.2.2.1 i + (h : ℂ) * L (u, (Real.sqrt t : ℂ) • s) i
    rw [← hZ i, Complex.real_smul, Complex.real_smul, add_mul, mul_add, mul_add,
      mul_mul_mul_comm (h : ℂ) (Z i), h0 i]
    ring
  · funext j
    change (1 - (p.1 + h • (Real.sqrt t : ℂ))) *
        ((t : ℂ) * s j + (h : ℂ) * ((Real.sqrt t : ℂ) * s j)) =
      (p.1 + h • (Real.sqrt t : ℂ)) *
        (p.2.2.2.1 j + h • (-((Real.sqrt t : ℂ) * s j)))
    rw [ht, hU]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring

end Cutting.Degeneration.Transport

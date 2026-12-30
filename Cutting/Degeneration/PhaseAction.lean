module

public import Cutting.Degeneration.ToricCoordinates
public import Mathlib.Analysis.Complex.Circle

/-!
# Projective rotations

The torus fixes the first homogeneous coordinate. Working with a
homogeneous lift makes the formula valid even on the face where
that coordinate vanishes.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open Filter Topology
namespace Cutting.Degeneration.Hopf

variable {κ : Type*}

/-- Ambient extension of the phase rotations to arbitrary complex factors. -/
def diagonal (a : κ → ℂ) (z : V κ) : V κ := (z.1, fun j => a j * z.2 j)

def turn (g : κ → Circle) (z : V κ) : V κ := diagonal (fun j => g j) z

theorem turn_apply (g : κ → Circle) (z : V κ) (j : κ) :
    (turn g z).2 j = g j * z.2 j := rfl

theorem turn_one (z : V κ) : turn 1 z = z := by
  exact Prod.ext rfl (funext fun j => one_mul _)

theorem turn_mul (g h : κ → Circle) (z : V κ) :
    turn (g*h) z = turn g (turn h z) := by
  exact Prod.ext rfl (funext fun j => mul_assoc (g j : ℂ) (h j) (z.2 j))

theorem turn_smul (g : κ → Circle) (a : ℂ) (z : V κ) :
    turn g (a • z) = a • turn g z :=
  Prod.ext rfl (funext fun j => mul_left_comm (g j : ℂ) a (z.2 j))

theorem turn_ne_zero (g : κ → Circle) {z : V κ} (hz : z ≠ 0) : turn g z ≠ 0 := by
  intro he
  apply hz
  rw [← turn_one z, ← inv_mul_cancel g, turn_mul, he]
  exact Prod.ext rfl (funext fun j => mul_zero _)

def toricRotate (g : κ → Circle) (p : Projectivization ℂ (V κ)) : Projectivization ℂ (V κ) :=
  Projectivization.mk ℂ (turn g p.rep) (turn_ne_zero g p.rep_ne_zero)

theorem toricRotate_mk (g : κ → Circle) (z : V κ) (hz : z ≠ 0) :
    toricRotate g (Projectivization.mk ℂ z hz) =
      Projectivization.mk ℂ (turn g z) (turn_ne_zero g hz) := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
  apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
  exact ⟨a, by rw [← ha, Units.smul_def, Units.smul_def, turn_smul]⟩

theorem toricRotate_one (p : Projectivization ℂ (V κ)) : toricRotate 1 p = p := by
  refine Eq.trans ?_ p.mk_rep
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨1, (one_smul ℂ _).trans (turn_one _).symm⟩

theorem toricRotate_mul (g h : κ → Circle) (p : Projectivization ℂ (V κ)) :
    toricRotate (g*h) p = toricRotate g (toricRotate h p) := by
  rw [← p.mk_rep, toricRotate_mk, toricRotate_mk, toricRotate_mk]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨1, (one_smul ℂ _).trans (turn_mul g h _).symm⟩

theorem diagonal_smooth (κ : Type*) [Fintype κ] :
    ContDiff ℝ ∞ (fun p : (κ → ℂ) × V κ => diagonal p.1 p.2) := by
  unfold diagonal
  fun_prop

variable [Fintype κ]

theorem turn_sq (g : κ → Circle) (z : V κ) : sq (turn g z) = sq z := by
  simp only [sq, turn_apply, map_mul, Circle.normSq_coe, one_mul]
  rfl

end Cutting.Degeneration.Hopf

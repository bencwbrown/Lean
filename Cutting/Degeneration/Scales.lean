module

public import Cutting.Degeneration.CutWeights

/-!
# Scaling of tagged points

A pair rotation and the cutting circle act simultaneously on the
ordinary coordinates and through the inverse character on the tag.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι : Type} [Fintype ι] {n : ℕ} {M : Type} [AddCommGroup M]

def Scales (D : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ) (t : ℝ)
    (x y : ArrayPoint ι n) : Prop :=
  ∃ (r : ι → ℂ) (γ : ℂ), (∀ i, r i ≠ 0) ∧ γ ≠ 0 ∧ (∀ v, ∏ i, r i ^ (D v i) = 1) ∧
    physical t y = rotateAmbient (Fin n) r γ γ (physical t x) ∧
    y none = (∏ i, r i ^ lam i)⁻¹ * (γ^d)⁻¹ * x none

end Cutting.Degeneration.Transport

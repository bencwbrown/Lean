module

public import Cutting.Degeneration.BoundaryFlow
public import Cutting.Degeneration.PositiveGradient
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Equivariance at positive time, including the walls

Rotating a curve gives another curve in the family. Rotating a test
velocity back by the inverse phases therefore tests the gradient
against all velocities at the rotated point, even at zero pairs.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {p X : Ambient ι κ}
  {r : ι → ℂ} {γ e : ℂ}

private theorem unit_ne_zero {z : ℂ} (h : Complex.normSq z = 1) : z ≠ 0 :=
  fun hz => one_ne_zero (h.symm.trans (Complex.normSq_eq_zero.mpr hz))

omit [Fintype ι] in
theorem rotateAmbient_mem_family (hr : ∀ i, Complex.normSq (r i) = 1)
    (γ e : ℂ) (hp : p ∈ family L) : rotateAmbient κ r γ e p ∈ family L := by
  obtain ⟨b, hp, hu⟩ := hp
  refine ⟨γ • b, ?_, ?_⟩
  · rw [map_smul, ← hp]
    funext i
    change r i * p.2.1 i * (γ / r i * p.2.2.1 i) = γ * (p.2.1 i * p.2.2.1 i)
    rw [mul_mul_mul_comm, mul_div_cancel₀ _ (unit_ne_zero (hr i))]
  · change (1 - p.1) • (γ • b.2) = p.1 • (γ • p.2.2.2.1)
    rw [smul_comm (1 - p.1), hu, smul_comm γ]

omit [Fintype ι] in
private theorem rotateAmbient_inv_rotate (hr : ∀ i, Complex.normSq (r i) = 1)
    (hγ : Complex.normSq γ = 1) (he : Complex.normSq e = 1) (p : Ambient ι κ) :
    rotateAmbient κ (fun i => (r i)⁻¹) γ⁻¹ e⁻¹ (rotateAmbient κ r γ e p) = p := by
  refine Prod.ext rfl (Prod.ext (funext fun i => inv_mul_cancel_left₀ (unit_ne_zero (hr i)) _)
    (Prod.ext (funext fun i => ?_) (Prod.ext (inv_smul_smul₀ (unit_ne_zero hγ) _)
      (inv_mul_cancel_left₀ (unit_ne_zero he) _))))
  change γ⁻¹ / (r i)⁻¹ * (γ / r i * p.2.2.1 i) = p.2.2.1 i
  rw [← mul_assoc, div_mul_div_comm, inv_mul_cancel₀ (unit_ne_zero hγ),
    inv_mul_cancel₀ (unit_ne_zero (hr i)), div_one, one_mul]

theorem FamilyVelocity.rotate (hX : FamilyVelocity L p X)
    (hr : ∀ i, Complex.normSq (r i) = 1) (γ e : ℂ) :
    FamilyVelocity L (rotateAmbient κ r γ e p) (rotateAmbient κ r γ e X) := by
  obtain ⟨a, ha, hd, hm⟩ := hX
  exact ⟨rotateAmbient κ r γ e ∘ a, congrArg _ ha,
    (rotateAmbient κ r γ e).hasFDerivAt.comp_hasDerivAt 0 hd,
    hm.mono fun _ h => rotateAmbient_mem_family hr γ e h⟩

theorem IsFamilyGradient.rotate (hX : IsFamilyGradient L p X)
    (hr : ∀ i, Complex.normSq (r i) = 1) (hγ : Complex.normSq γ = 1)
    (he : Complex.normSq e = 1) :
    IsFamilyGradient L (rotateAmbient κ r γ e p) (rotateAmbient κ r γ e X) := by
  refine ⟨hX.1.rotate hr γ e, fun Y hY => ?_⟩
  have hr' (i) : Complex.normSq (r i)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hγ' : Complex.normSq γ⁻¹ = 1 := by rw [map_inv₀, hγ, inv_one]
  have he' : Complex.normSq e⁻¹ = 1 := by rw [map_inv₀, he, inv_one]
  have hv := hY.rotate hr' γ⁻¹ e⁻¹
  rw [rotateAmbient_inv_rotate hr hγ he] at hv
  rw [← flatMetric_rotate hr' hγ' he', rotateAmbient_inv_rotate hr hγ he, hX.2 _ hv]
  rfl

theorem positive_rotate_field (hL : Function.Injective L) (hp : p ∈ family L)
    (ht : p.1 ≠ 0) (hr : ∀ i, Complex.normSq (r i) = 1)
    (hγ : Complex.normSq γ = 1) (he : Complex.normSq e = 1) :
    familyField L (rotateAmbient κ r γ e p) = rotateAmbient κ r γ e (familyField L p) := by
  have hg := (positive_gradient_spec hL (rotateAmbient_mem_family hr γ e hp) ht).unique
    ((positive_gradient_spec hL hp ht).rotate hr hγ he)
  unfold familyField familyGradSq
  rw [hg, flatMetric_rotate hr hγ he, map_smul]

end Cutting.Degeneration.Transport

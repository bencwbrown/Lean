module

public import Cutting.Degeneration.VerticalLift
public import Cutting.Degeneration.TransportFlat
import Mathlib.Tactic.Ring

/-!
# Infinitesimal preservation of the moments

The imaginary weights of the complex scalings give vertical rotations.
Pairing against them reads off the differentials of all the retained
moments, even when the corresponding orbit generator vanishes.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem balance_fderiv (a X : Ambient ι κ) (i : ι) :
    fderiv ℝ balance a X i = dot (a.2.1 i) (X.2.1 i) - dot (a.2.2.1 i) (X.2.2.1 i) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) a
  have hz := hasFDerivAt_pi'.mp h.snd.fst
  have hw := hasFDerivAt_pi'.mp h.snd.snd.fst
  have hd := coordMoment_contDiff.differentiable (by simp)
  have hb := hasFDerivAt_pi.mpr fun j =>
    ((hd _).hasFDerivAt.comp a (hz j)).sub ((hd _).hasFDerivAt.comp a (hw j))
  erw [hb.fderiv]
  exact congrArg₂ (· - ·) (coordMoment_dot _ _) (coordMoment_dot _ _)

private theorem det_weight (z u : ℂ) (r : ℝ) :
    planeDet u (Complex.I * (r : ℂ) * z) = r * dot z u := by
  simp [planeDet, dot]
  ring

/-- The parameters r, c and d are angular speeds in radians. The
cutting circle acts on y as well as w and U, so y has speed c+d. -/
theorem flatForm_rotation (a X : Ambient ι κ) (r : ι → ℝ) (c d : ℝ) :
    flatForm ι κ ![X, weightVelocity a (fun i => Complex.I * (r i : ℂ))
      (Complex.I * (c : ℂ)) (Complex.I * ((c + d : ℝ) : ℂ))] =
      ((∑ i, r i * fderiv ℝ balance a X i) + c * fderiv ℝ amount a X +
        d * fderiv ℝ coordMoment a.2.2.2.2 X.2.2.2.2) / (2 * Real.pi) := by
  have hs (i : ι) : Complex.I * (c : ℂ) - Complex.I * (r i : ℂ) =
      Complex.I * ((c - r i : ℝ) : ℂ) := by rw [Complex.ofReal_sub, mul_sub]
  have ht : planeDet X.1 0 = 0 := by simp [planeDet]
  simp only [flatForm_apply, weightVelocity, hs, Pi.smul_apply, smul_eq_mul, ht, det_weight,
    balance_fderiv, amount_fderiv, amountVelocity, coordMoment_dot, mul_sub, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Any symplectically horizontal velocity annihilates the difference
moments, the cutting moment and the auxiliary moment simultaneously. -/
theorem horizontal_moments (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) {b : Model ι κ}
    (hb : b ∈ domain ι κ) (X : Ambient ι κ)
    (hh : ∀ w : Model ι κ, w.1 = 0 → flatForm ι κ ![X, fderiv ℝ (writeChart L ℓ) b w] = 0) :
    fderiv ℝ balance (writeChart L ℓ b) X = 0 ∧
    fderiv ℝ amount (writeChart L ℓ b) X = 0 ∧
    fderiv ℝ coordMoment (writeChart L ℓ b).2.2.2.2 X.2.2.2.2 = 0 := by
  let a := writeChart L ℓ b
  have H (r : ι → ℝ) (c d : ℝ) :
      (∑ i, r i * fderiv ℝ balance a X i) + c * fderiv ℝ amount a X +
        d * fderiv ℝ coordMoment a.2.2.2.2 X.2.2.2.2 = 0 := by
    obtain ⟨w, hw, he⟩ := weightVelocity_lift L ℓ hb (fun i => Complex.I * (r i : ℂ))
      (Complex.I * (c : ℂ)) (Complex.I * ((c + d : ℝ) : ℂ))
    have h := hh w hw
    rw [he, flatForm_rotation] at h
    exact (div_eq_zero_iff.mp h).resolve_right (mul_pos zero_lt_two Real.pi_pos).ne'
  refine ⟨?_, ?_, ?_⟩
  · classical
    funext i
    simpa [a] using H (fun j => if j = i then 1 else 0) 0 0
  · simpa [a] using H 0 1 0
  · simpa [a] using H 0 0 1

end Cutting.Degeneration.Transport

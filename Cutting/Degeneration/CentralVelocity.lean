module

public import Cutting.Degeneration.HorizontalMoments
public import Cutting.Degeneration.ReducedMoments
import Mathlib.Tactic.Ring

/-!
# Contraction with the central torus generators

A pair turns in opposite directions to preserve its product. Each
tail coordinate turns independently. We measure all these rotations
in turns per unit time, so the factor of 2π in each velocity cancels
the denominator in the ambient symplectic form.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem tailMoment_fderiv_none (p v : Ambient ι κ) :
    fderiv ℝ tailMoment p v none = dot p.2.2.2.2 v.2.2.2.2 := by
  have h := hasFDerivAt_pi'.mp
    (((tailMoment_smooth ι κ).differentiable (by simp) p).hasFDerivAt) none
  have h₀ := hasFDerivAt_id (𝕜 := ℝ) p
  have hd := ((coordMoment_contDiff.differentiable (by simp)) _).hasFDerivAt.comp p
    h₀.snd.snd.snd.snd
  have he := h.unique hd
  exact (congrArg (fun f => f v) he).trans (coordMoment_dot _ _)

theorem tailMoment_fderiv_some (p v : Ambient ι κ) (j : κ) :
    fderiv ℝ tailMoment p v (some j) = dot (p.2.2.2.1 j) (v.2.2.2.1 j) := by
  have h := hasFDerivAt_pi'.mp
    (((tailMoment_smooth ι κ).differentiable (by simp) p).hasFDerivAt) (some j)
  have h₀ := hasFDerivAt_id (𝕜 := ℝ) p
  have hd := ((coordMoment_contDiff.differentiable (by simp)) _).hasFDerivAt.comp p
    (hasFDerivAt_pi'.mp h₀.snd.snd.snd.fst j)
  have he := h.unique hd
  exact (congrArg (fun f => f v) he).trans (coordMoment_dot _ _)

/-- Velocity of one complex coordinate rotating at speed r. -/
def phaseVelocity (r : ℝ) (z : ℂ) : ℂ := ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I * z

def centralVelocity (p : Ambient ι κ) (r : ι → ℝ) (a : Option κ → ℝ) : Ambient ι κ :=
  (0, fun i => phaseVelocity (r i) (p.2.1 i),
    fun i => phaseVelocity (-r i) (p.2.2.1 i),
    fun j => phaseVelocity (a (some j)) (p.2.2.2.1 j), phaseVelocity (a none) p.2.2.2.2)

theorem planeDet_phaseVelocity (v z : ℂ) (r : ℝ) :
    planeDet v (phaseVelocity r z) = (2 * Real.pi) * (r * dot z v) := by
  simp [phaseVelocity, planeDet, dot]
  ring

theorem dot_phaseVelocity (z : ℂ) (r : ℝ) : dot z (phaseVelocity r z) = 0 := by
  simp [phaseVelocity, dot]
  ring

/-- Contraction against an arbitrary ambient variation gives the
differential of the weighted sum of the retained moments. -/
theorem central_contraction (p v : Ambient ι κ) (r : ι → ℝ) (a : Option κ → ℝ) :
    flatForm ι κ ![v, centralVelocity p r a] =
      (∑ i, r i * fderiv ℝ balance p v i) + ∑ j, a j * fderiv ℝ tailMoment p v j := by
  have hz : planeDet v.1 0 = 0 := by simp [planeDet]
  rw [flatForm_apply, Fintype.sum_option, div_eq_iff (mul_pos zero_lt_two Real.pi_pos).ne']
  simp only [centralVelocity, hz, planeDet_phaseVelocity, balance_fderiv,
    tailMoment_fderiv_none, tailMoment_fderiv_some, mul_sub, neg_mul, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

theorem central_isotropic (p : Ambient ι κ) (r : ι → ℝ) (a : Option κ → ℝ)
    (s : ι → ℝ) (b : Option κ → ℝ) :
    flatForm ι κ ![centralVelocity p r a, centralVelocity p s b] = 0 := by
  rw [central_contraction, Fintype.sum_option]
  simp [balance_fderiv, tailMoment_fderiv_none, tailMoment_fderiv_some, centralVelocity,
    dot_phaseVelocity]

end Cutting.Degeneration.Transport

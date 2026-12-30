module

public import Cutting.Degeneration.CentralVelocity
public import Cutting.Degeneration.CentralActionCut
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# The actual rotation curves on the central cut

Exponentiating the real speeds gives a one-parameter subgroup of
the larger central torus. Integral speeds give period one. We compute
the derivative at every time, including at points where some of the
coordinates vanish, and apply the ambient contraction identity.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*}

def centralTime (r : ι → ℝ) (a : Option κ → ℝ) (t : ℝ) : CentralPhases ι κ :=
  (fun i => Circle.exp (2 * Real.pi * r i * t),
    fun j => Circle.exp (2 * Real.pi * a j * t))

@[simp] theorem centralTime_zero (r : ι → ℝ) (a : Option κ → ℝ) : centralTime r a 0 = 1 := by
  exact Prod.ext (funext fun i => by simp [centralTime]) (funext fun j => by simp [centralTime])

theorem centralTime_add (r : ι → ℝ) (a : Option κ → ℝ) (s t : ℝ) :
    centralTime r a (s + t) = centralTime r a s * centralTime r a t := by
  exact Prod.ext (funext fun i => by simp [centralTime, mul_add, Circle.exp_add])
    (funext fun j => by simp [centralTime, mul_add, Circle.exp_add])

private theorem phase_int (n : ℤ) : Circle.exp (2 * Real.pi * n * 1) = 1 := by
  apply Circle.ext
  rw [Circle.coe_exp, show (((2 * Real.pi * n * 1 : ℝ) : ℂ) * Complex.I) =
    (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  rfl

theorem centralTime_periodic (r : ι → ℤ) (a : Option κ → ℤ) :
    Function.Periodic (centralTime (fun i => r i) (fun j => a j)) 1 := by
  have h : centralTime (fun i => r i) (fun j => a j) 1 = 1 :=
    Prod.ext (funext fun i => phase_int (r i)) (funext fun j => phase_int (a j))
  intro t
  rw [centralTime_add, h, mul_one]

private theorem phase_deriv (z : ℂ) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => (Circle.exp (2 * Real.pi * r * s) : ℂ) * z)
      (phaseVelocity r ((Circle.exp (2 * Real.pi * r * t) : ℂ) * z)) t := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
    ((2 * Real.pi * r : ℝ) : ℂ)).mul_const Complex.I).cexp.mul_const z
  simpa [phaseVelocity, Circle.coe_exp, Complex.ofRealCLM_apply, mul_assoc, mul_comm,
    mul_left_comm] using h

private theorem phase_inv (r s : ℝ) :
    (1 : ℂ) / (Circle.exp (2 * Real.pi * r * s) : ℂ) =
      (Circle.exp (2 * Real.pi * (-r) * s) : ℂ) := by
  simp [Circle.coe_exp, mul_neg, neg_mul]

private theorem phase_vector_deriv {α : Type*} [Fintype α] (t : ℝ) (q : α → ℂ) (b : α → ℝ) :
      HasDerivAt (fun s : ℝ => fun i => (Circle.exp (2 * Real.pi * b i * s) : ℂ) * q i)
        (fun i => phaseVelocity (b i) ((Circle.exp (2 * Real.pi * b i * t) : ℂ) * q i)) t :=
    hasDerivAt_pi.mpr fun i => phase_deriv (q i) (b i) t

variable [Fintype ι] [Fintype κ]

theorem centralTurn_deriv_at (p : Ambient ι κ) (r : ι → ℝ) (a : Option κ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => centralTurnAmbient (centralTime r a s) p)
      (centralVelocity (centralTurnAmbient (centralTime r a t) p) r a) t := by
  have hz := phase_vector_deriv t p.2.1 r
  have hw := phase_vector_deriv t p.2.2.1 (fun i => -r i)
  have hU := phase_vector_deriv t p.2.2.2.1 (fun j => a (some j))
  have hy := phase_deriv p.2.2.2.2 (a none) t
  have h := (hasDerivAt_const t p.1).prodMk (hz.prodMk (hw.prodMk (hU.prodMk hy)))
  simpa only [centralTurnAmbient, centralTime, centralVelocity, phase_inv] using h

theorem centralTurn_deriv (p : Ambient ι κ) (r : ι → ℝ) (a : Option κ → ℝ) :
    HasDerivAt (fun t => centralTurnAmbient (centralTime r a t) p)
      (centralVelocity p r a) 0 := by
  have h := centralTurn_deriv_at p r a 0
  have hz : centralTurnAmbient (centralTime r a 0) p = p := by
    simp [centralTurnAmbient]
  rwa [hz] at h

/-- The central velocity is realised by a path in the central cut.
Consequently the contraction formula applies to its actual generators. -/
theorem centralTurnCut_deriv {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ}
    (x : cutLocus L A d 0) (r : ι → ℝ) (a : Option κ → ℝ) :
    HasDerivAt (fun t => (centralTurnCut (centralTime r a t) x).val)
      (centralVelocity x.val r a) 0 :=
  centralTurn_deriv x.val r a

end Cutting.Degeneration.Transport

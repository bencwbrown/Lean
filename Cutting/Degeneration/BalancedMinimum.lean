module

public import Cutting.Degeneration.MomentCost
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# The moment equations at a minimum of the tagged cost

Scaling by a real weight row preserves the constrained set. The
derivative of the logarithmic tag term is the tag weight, while each
ordinary coordinate contributes its weight times half its squared
modulus. Their sum vanishes at the minimum.
-/

@[expose] public noncomputable section

open Filter Set
namespace Cutting.Degeneration

variable {I J : Type} [Fintype I]

private theorem ordinary_derivative (r : ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.normSq ((Real.exp (t*r) : ℂ) * z) / 4)
      (r * (Complex.normSq z / 2)) 0 := by
  have he := ((hasDerivAt_id' (0 : ℝ)).mul_const r).exp
  have hd := ((he.mul he).mul_const (Complex.normSq z)).div_const 4
  simp only [zero_mul,Real.exp_zero,one_mul,mul_one] at hd
  simp only [map_mul,Complex.normSq_ofReal]
  apply hd.congr_deriv
  ring

private theorem tag_derivative (r : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖(Real.exp (t*r) : ℂ) * z‖) r 0 := by
  have he : (fun t : ℝ => Real.log ‖(Real.exp (t*r) : ℂ) * z‖) =
      (fun t : ℝ => t*r + Real.log ‖z‖) := by
    funext t
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hz),Real.log_exp]
  rw [he]
  simpa only [one_mul] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const r).add_const (Real.log ‖z‖))

theorem momentCost_derivative (w : Option I → ℤ) (x : Option I → ℂ) (hx : x none ≠ 0) :
    HasDerivAt (fun t : ℝ => momentCost (fun i => (Real.exp (t * (w i : ℝ)) : ℂ) * x i))
      (∑ i, (w i : ℝ) * mass x i) 0 := by
  rw [Fintype.sum_option,show mass x none = 1 from rfl,mul_one]
  exact (tag_derivative (w none) hx).add (HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => ordinary_derivative (w (some i)) (x (some i)))

theorem balanced_minimum (W : J → Option I → ℤ) (S : Set (Option I → ℂ))
    (hne : S.Nonempty) (hcl : IsClosed S)
    (hact : ∀ x ∈ S, ∀ j : J, ∀ t : ℝ, (fun i => (Real.exp (t * (W j i : ℝ)) : ℂ) * x i) ∈ S)
    (hb : ∃ n : Option I → ℕ, 0 < n none ∧ ∃ b : ℂ, b ≠ 0 ∧ ∀ x ∈ S, (∏ i, x i ^ n i) = b) :
    ∃ x ∈ S, Balanced W x := by
  obtain ⟨x,hx,hz,hmin⟩ := momentCost_minimum S hne hcl hb
  refine ⟨x,hx,fun j => ?_⟩
  let p := fun (t : ℝ) i => (Real.exp (t * (W j i : ℝ)) : ℂ) * x i
  have h0 : p 0 = x := by funext i; simp [p]
  have hm : IsLocalMin (fun t => momentCost (p t)) 0 :=
    Eventually.of_forall fun t => by
      change momentCost (p 0) ≤ momentCost (p t)
      rw [h0]
      exact hmin _ (hact x hx j t)
  exact hm.hasDerivAt_eq_zero (momentCost_derivative _ x hz)

end Cutting.Degeneration

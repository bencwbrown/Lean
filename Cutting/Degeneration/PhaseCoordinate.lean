module

public import Cutting.Degeneration.ResidualPhases
import Cutting.Degeneration.RadialJacobian
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Phases relative to a reference coordinate

The phase is only used where its coordinate does not vanish. Dividing
by its value at the base point fixes the chosen representative.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology Set
namespace Cutting.Degeneration.Transport

namespace ChartPhase

def unit (z : ℂ) : Circle :=
  ⟨if z = 0 then 1 else z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    split
    · exact norm_one
    next hz =>
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)])⟩

theorem unit_coe {z : ℂ} (hz : z ≠ 0) :
    (unit z : ℂ) = z / (‖z‖ : ℂ) := by
  change (if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)) = _
  exact ite_eq_right hz

theorem unit_mul (u : Circle) {z : ℂ} (hz : z ≠ 0) :
    unit ((u : ℂ) * z) = u * unit z := by
  apply Circle.ext
  rw [unit_coe (mul_ne_zero (Circle.coe_ne_zero _) hz), Circle.coe_mul,unit_coe hz,
    norm_mul,Circle.norm_coe,one_mul,mul_div_assoc]

def relative (a z : ℂ) := unit z / unit a

theorem relative_self (a : ℂ) : relative a a = 1 := div_self' _

theorem relative_mul (a : ℂ) (u : Circle) {z : ℂ} (hz : z ≠ 0) :
    relative a ((u : ℂ) * z) = u * relative a z := by
  rw [relative,relative,unit_mul u hz,mul_div_assoc]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}

theorem relative_smooth (a : ℂ) {f : V → ℂ}
    (hf : ContDiffAt ℝ ∞ f x) (hn : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (relative a (f y) : ℂ)) x := by
  have h : ContDiffAt ℝ ∞ (fun y => (‖f y‖ : ℂ)) x := by
    simp only [Complex.norm_def]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((normSq_contDiff.contDiffAt.comp x hf).sqrt (Complex.normSq_pos.mpr hn).ne')
  have hu : ContDiffAt ℝ ∞ (fun y => (unit (f y) : ℂ)) x := by
    apply ContDiffAt.congr_of_eventuallyEq
      (hf.mul (h.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))))
    filter_upwards [hf.continuousAt.eventually_ne hn] with y hy
    rw [unit_coe hy,div_eq_mul_inv]
    rfl
  exact hu.div_const _

theorem div_smooth {f g : V → Circle}
    (hf : ContDiffAt ℝ ∞ (fun y => (f y : ℂ)) x)
    (hg : ContDiffAt ℝ ∞ (fun y => (g y : ℂ)) x) :
    ContDiffAt ℝ ∞ (fun y => ((f y / g y : Circle) : ℂ)) x := by
  change ContDiffAt ℝ ∞ (fun y => (f y : ℂ) / g y) x
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv (Circle.coe_ne_zero _))

theorem zpow_smooth {f : V → Circle}
    (hf : ContDiffAt ℝ ∞ (fun y => (f y : ℂ)) x) (n : ℤ) :
    ContDiffAt ℝ ∞ (fun y => ((f y ^ n : Circle) : ℂ)) x := by
  change ContDiffAt ℝ ∞ (fun y => (f y : ℂ) ^ n) x
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,zpow_natCast]
    exact hf.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (hf.pow _).inv (pow_ne_zero _ (Circle.coe_ne_zero _))

theorem map_smooth {I J : Type} [Fintype I] (W : J → I → ℤ) {f : V → I → Circle}
    (hf : ∀ i, ContDiffAt ℝ ∞ (fun y => (f y i : ℂ)) x) (j : J) :
    ContDiffAt ℝ ∞ (fun y => (phaseMap W (f y) j : ℂ)) x := by
  classical
  suffices ∀ s : Finset I, ContDiffAt ℝ ∞
      (fun y => ((∏ i ∈ s, f y i ^ W j i : Circle) : ℂ)) x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Circle.coe_mul]
    exact (zpow_smooth (f := fun y => f y i) (hf i) _).mul ih

end ChartPhase

end Cutting.Degeneration.Transport

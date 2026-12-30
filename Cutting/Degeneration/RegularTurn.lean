module

public import Cutting.Degeneration.CentralContraction
public import Cutting.Degeneration.CommonMoments
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Transporting the central rotations to the regular locus

Over regular balances the two directions of transport give smooth
maps along arbitrary smooth parametrisations. Conjugating the central
action therefore gives a smooth action in the same sense, allowing
the phases and the balance to vary simultaneously.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)}

def transfer (hL : Function.Injective L) (d : ℝ) :
    regularLocus L d 1 ≃ₜ regularLocus L d 0 :=
  regularLocusHomeomorph hL d (s := 1) (r := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩

theorem transfer_balance (hL : Function.Injective L) (d : ℝ) (x : regularLocus L d 1) :
    balance (transfer hL d x).val = balance x.val :=
  (moveRegular_spec hL d ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ x).2.1

def regularTurn (hL : Function.Injective L) (d : ℝ) (θ : CentralPhases ι κ)
    (x : regularLocus L d 1) : regularLocus L d 1 :=
  (transfer hL d).symm
    (centralTurnCut (A := {ℓ | RegularLevel ℓ d}) θ (transfer hL d x))

theorem transfer_regularTurn (hL : Function.Injective L) (d : ℝ) (θ : CentralPhases ι κ)
    (x : regularLocus L d 1) :
    (transfer hL d (regularTurn hL d θ x)).val =
      centralTurnAmbient θ (transfer hL d x).val := by
  erw [regularTurn, Homeomorph.apply_symm_apply]
  rfl

theorem regularTurn_balance (hL : Function.Injective L) (d : ℝ) (θ : CentralPhases ι κ)
    (x : regularLocus L d 1) : balance (regularTurn hL d θ x).val = balance x.val := by
  rw [← transfer_balance hL d, transfer_regularTurn, balance_centralTurnAmbient, transfer_balance]

theorem regularTurn_one (hL : Function.Injective L) (d : ℝ) (x : regularLocus L d 1) :
    regularTurn hL d 1 x = x := by
  erw [regularTurn, centralTurnCut_one, Homeomorph.symm_apply_apply]

theorem regularTurn_mul (hL : Function.Injective L) (d : ℝ) (θ φ : CentralPhases ι κ)
    (x : regularLocus L d 1) :
    regularTurn hL d (θ * φ) x = regularTurn hL d θ (regularTurn hL d φ x) := by
  unfold regularTurn
  erw [centralTurnCut_mul, Homeomorph.apply_symm_apply]

theorem continuous_regularTurn (hL : Function.Injective L) (d : ℝ) :
    Continuous (fun z : CentralPhases ι κ × regularLocus L d 1 => regularTurn hL d z.1 z.2) :=
  (transfer hL d).symm.continuous.comp
    ((continuous_centralTurnCut (A := {ℓ | RegularLevel ℓ d})).comp
      (continuous_fst.prodMk ((transfer hL d).continuous.comp continuous_snd)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem transfer_pullback (hL : Function.Injective L) (d : ℝ)
    (f : E → regularLocus L d 1) {x : E}
    (hf : ContDiffAt ℝ ∞ (fun y => (f y).val) x) :
    PreservesPullbackAt (transfer hL d) f x :=
  regularLocus_pullback hL d ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ f hf

theorem transfer_symm_pullback (hL : Function.Injective L) (d : ℝ)
    (f : E → regularLocus L d 0) {x : E}
    (hf : ContDiffAt ℝ ∞ (fun y => (f y).val) x) :
    PreservesPullbackAt (transfer hL d).symm f x :=
  regularLocus_pullback hL d ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ f hf

theorem regularTurn_smooth (hL : Function.Injective L) (d : ℝ)
    (θ : E → CentralPhases ι κ) (f : E → regularLocus L d 1) {x : E}
    (hr : ∀ i, ContDiffAt ℝ ∞ (fun y => ((θ y).1 i : ℂ)) x)
    (ha : ∀ j, ContDiffAt ℝ ∞ (fun y => ((θ y).2 j : ℂ)) x)
    (hf : ContDiffAt ℝ ∞ (fun y => (f y).val) x) :
    ContDiffAt ℝ ∞ (fun y => (regularTurn hL d (θ y) (f y)).val) x := by
  let p := fun y => (transfer hL d (f y)).val
  have hp : ContDiffAt ℝ ∞ p x := (transfer_pullback hL d f hf).1
  have ht : ContDiffAt ℝ ∞ (fun y => centralTurnAmbient (θ y) (p y)) x := by
    refine hp.fst.prodMk ((contDiffAt_pi.mpr fun i =>
      (hr i).mul (contDiffAt_pi.mp hp.snd.fst i)).prodMk ?_)
    refine (contDiffAt_pi.mpr fun i => ?_).prodMk
      ((contDiffAt_pi.mpr fun j => (ha (some j)).mul
        (contDiffAt_pi.mp hp.snd.snd.snd.fst j)).prodMk ((ha none).mul hp.snd.snd.snd.snd))
    have hdiv : ContDiffAt ℝ ∞ (fun y => (1 : ℂ) / ((θ y).1 i : ℂ)) x := by
      simp only [one_div]
      exact (hr i).inv (Circle.coe_ne_zero _)
    exact hdiv.mul (contDiffAt_pi.mp hp.snd.snd.fst i)
  exact (transfer_symm_pullback hL d
    (fun y => centralTurnCut (A := {ℓ | RegularLevel ℓ d}) (θ y) (transfer hL d (f y))) ht).1

theorem centralTime_smooth (r : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => (Circle.exp (2 * Real.pi * r * t) : ℂ)) := by
  simp only [Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞
    (fun t : ℝ => 2 * Real.pi * r * t) by fun_prop)).mul contDiff_const).cexp

theorem regularTurn_time_smooth (hL : Function.Injective L) (d : ℝ)
    (r : ι → ℝ) (a : Option κ → ℝ) (x : regularLocus L d 1) :
    ContDiff ℝ ∞ (fun t => (regularTurn hL d (centralTime r a t) x).val) :=
  contDiff_iff_contDiffAt.mpr fun _ => regularTurn_smooth hL d (centralTime r a) (fun _ => x)
    (fun i => (centralTime_smooth (r i)).contDiffAt)
    (fun j => (centralTime_smooth (a j)).contDiffAt) contDiffAt_const

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.RegularTurn

/-!
# Preservation of the form by the transported action

Each central rotation is linear and preserves the oriented area on
each complex coordinate. Its pullback is therefore the same flat
form. Transporting this identity back gives preservation of the form
along every smooth family in the regular source.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)}

/-- For fixed phases the central action extends linearly to the
entire ambient space. -/
def centralTurnLinear (θ : CentralPhases ι κ) : Ambient ι κ →L[ℝ] Ambient ι κ :=
  (ContinuousLinearMap.id ℝ ℂ).prodMap ((diagonalPhase fun i => θ.1 i).prodMap
    ((diagonalPhase fun i => (1 : ℂ) / θ.1 i).prodMap
      ((diagonalPhase fun j => θ.2 (some j)).prodMap
        ((θ.2 none : ℂ) • ContinuousLinearMap.id ℝ ℂ))))

omit [Fintype ι] [Fintype κ] in
theorem centralTurnLinear_apply (θ : CentralPhases ι κ) (p : Ambient ι κ) :
    centralTurnLinear θ p = centralTurnAmbient θ p := rfl

theorem flatForm_centralTurnAmbient (θ : CentralPhases ι κ) (u v : Ambient ι κ) :
    flatForm ι κ ![centralTurnAmbient θ u, centralTurnAmbient θ v] = flatForm ι κ ![u, v] := by
  have hw (z : Circle) : Complex.normSq ((1 : ℂ) / z) = 1 := by
    rw [Complex.normSq_div, Circle.normSq_coe, map_one, div_one]
  simp only [flatForm_apply, centralTurnAmbient, planeDet_mul, hw, Circle.normSq_coe, one_mul]

theorem regularTurn_continuous (hL : Function.Injective L) (d : ℝ) (θ : CentralPhases ι κ) :
    Continuous (regularTurn hL d θ) := by
  have hc : Continuous (fun x : regularLocus L d 1 => (θ, x)) :=
    continuous_const.prodMk continuous_id
  have hh := (continuous_regularTurn hL d).comp hc
  simpa only [Function.comp_def] using hh

def regularTurnHomeomorph (hL : Function.Injective L) (d : ℝ) (θ : CentralPhases ι κ) :
    regularLocus L d 1 ≃ₜ regularLocus L d 1 where
  toFun := regularTurn hL d θ
  invFun := regularTurn hL d θ⁻¹
  left_inv x := by rw [← regularTurn_mul, inv_mul_cancel, regularTurn_one]
  right_inv x := by rw [← regularTurn_mul, mul_inv_cancel, regularTurn_one]
  continuous_toFun := regularTurn_continuous hL d θ
  continuous_invFun := regularTurn_continuous hL d θ⁻¹

theorem regularTurnHomeomorph_apply (hL : Function.Injective L) (d : ℝ)
    (θ : CentralPhases ι κ) (x : regularLocus L d 1) :
    regularTurnHomeomorph hL d θ x = regularTurn hL d θ x := rfl

theorem regularTurn_pullback (hL : Function.Injective L) (d : ℝ) (θ : CentralPhases ι κ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → regularLocus L d 1) {x : E}
    (hf : ContDiffAt ℝ ∞ (fun y => (f y).val) x) :
    PreservesPullbackAt (regularTurnHomeomorph hL d θ) f x := by
  let g := fun y => regularTurn hL d θ (f y)
  have hg : ContDiffAt ℝ ∞ (fun y => (g y).val) x :=
    regularTurn_smooth hL d (fun _ => θ) f (fun _ => contDiffAt_const)
      (fun _ => contDiffAt_const) hf
  let p := fun y => (transfer hL d (f y)).val
  let q := fun y => (transfer hL d (g y)).val
  have hp := transfer_pullback hL d f hf
  have hq := transfer_pullback hL d g hg
  have he : q = centralTurnLinear θ ∘ p :=
    funext fun y => transfer_regularTurn hL d θ (f y)
  have hpd : DifferentiableAt ℝ p x := hp.1.differentiableAt (by simp)
  have hd (u : E) : fderiv ℝ q x u = centralTurnAmbient θ (fderiv ℝ p x u) := by
    rw [he, ((centralTurnLinear θ).hasFDerivAt.comp x hpd.hasFDerivAt).fderiv]
    rfl
  refine ⟨hg, fun u v => ?_⟩
  exact (hq.2 u v).symm.trans (by
    change flatForm ι κ ![fderiv ℝ q x u, fderiv ℝ q x v] = _
    rw [hd, hd, flatForm_centralTurnAmbient]
    exact hp.2 u v)

end Cutting.Degeneration.Transport

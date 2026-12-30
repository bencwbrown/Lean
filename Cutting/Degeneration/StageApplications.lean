module

public import Cutting.Degeneration.HyperExp
public import Cutting.Degeneration.SliceReturn

/-!
# The two compact actions used to form finite slices

The angular coordinates give smooth families of linear operators for
both the first hyperkähler quotient and the simultaneous cut. Their
velocities are exactly the generators used in the tangent quotients.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false

def stageAction : SliceAction (StageAmbient ι) (stageLie W) (stageGroup W) where
  act := stageAct W
  one := stageAct_one W
  mul := stageAct_mul W
  continuous := stageAct_continuous W
  exp := stageExp W
  exp_zero := stageExp_zero W
  exp_cont := stageExp_continuous W
  smooth := stageExp_smooth W
  log := stageLog W
  log_one := stageLog_one W
  log_cont := stageLog_continuousAt W
  exp_log := stageExp_log W

def hyperAction :
    SliceAction ((ι → ℂ) × (ι → ℂ)) (hyperLie (normalMap W)) (phaseMap W).ker where
  act := hyperLinear W
  one := hyperLinear_one W
  mul := hyperLinear_mul W
  continuous := hyperLinear_continuous W
  exp := hyperExp W
  exp_zero := hyperExp_zero W
  exp_cont := hyperExp_continuous W
  smooth := hyperExp_smooth W
  log := hyperLog W
  log_one := hyperLog_one W
  log_cont := hyperLog_continuousAt W
  exp_log := hyperExp_log W

theorem stageAction_velocity (p : StageAmbient ι) (a : stageLie W) :
    (stageAction W).velocity p a = originalVertical p a :=
  stageExp_fderiv W p a

theorem hyperAction_velocity (p : (ι → ℂ) × (ι → ℂ)) (a : hyperLie (normalMap W)) :
    (hyperAction W).velocity p a = hyperVertical p a :=
  hyperExp_fderiv W p a

theorem stageAction_finite {p : StageAmbient ι}
    (h : CombinedCutRegular (normalMap W) lam d) (hp : p ∈ originalLevel W lam d) :
    Finite ((stageAction W).stabiliser p) :=
  simultaneousIsotropy_finite W ⟨p,hp⟩ h

theorem hyperAction_finite {p : (ι → ℂ) × (ι → ℂ)}
    (h : HyperRegular (normalMap W) lam) (hp : p ∈ hyperLevel W lam) :
    Finite ((hyperAction W).stabiliser p) :=
  Set.finite_coe_iff.mpr (hyperLinear_finite W h hp)

end Cutting.Degeneration.Transport

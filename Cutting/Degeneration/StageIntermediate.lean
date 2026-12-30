module

public import Cutting.Degeneration.StageApplications
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The intermediate circle level as a quotient by the kernel torus

Keep the cutting line while imposing the combined moment equations.
Dividing this level by K alone gives the circle level inside the first
quotient times the line. The finite stabiliser and injective infinitesimal
action follow by restriction from the simultaneous cut. Thus this
construction needs regularity only on the combined level.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff

namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

private theorem intermediate_exp (a : hyperLie (normalMap W)) :
    (hyperExp W a, (1 : Circle)) = stageExp W (a,0) :=
  Prod.ext rfl Circle.exp_zero.symm

def intermediateAction :
    SliceAction (StageAmbient ι) (hyperLie (normalMap W)) (phaseMap W).ker where
  act k := stageAct W (k,1)
  one := stageAct_one W
  mul := by
    intro g h p
    have hmul := stageAct_mul W (g,1) (h,1) p
    rwa [Prod.mk_mul_mk,one_mul] at hmul
  continuous := (stageAct_continuous W).comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  exp := hyperExp W
  exp_zero := hyperExp_zero W
  exp_cont := hyperExp_continuous W
  smooth := by
    simp only [intermediate_exp]
    exact (stageExp_smooth W).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  log := hyperLog W
  log_one := hyperLog_one W
  log_cont := hyperLog_continuousAt W
  exp_log := hyperExp_log W

theorem intermediateAction_mem (k : (phaseMap W).ker) :
    MapsTo ((intermediateAction W).act k) (originalLevel W lam d) (originalLevel W lam d) :=
  fun _ hp => stageAct_mem W (k,1) hp

theorem intermediateAction_velocity (p : StageAmbient ι) (a : hyperLie (normalMap W)) :
    (intermediateAction W).velocity p a = originalVertical p (a,0) := by
  have hd : DifferentiableAt ℝ (fun u => stageAct W (stageExp W u) p) 0 :=
    ((stageExp_smooth W).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0
  let i := ContinuousLinearMap.inl ℝ (hyperLie (normalMap W)) ℝ
  have he := hd.hasFDerivAt.comp (f := i) 0 i.hasFDerivAt
  change fderiv ℝ (fun u => stageAct W (hyperExp W u,1) p) 0 a = _
  simp only [intermediate_exp]
  exact (DFunLike.congr_fun he.fderiv a).trans (stageExp_fderiv W p (a,0))

theorem intermediateAction_tangent {p : StageAmbient ι} (hp : p ∈ originalLevel W lam d)
    (a : hyperLie (normalMap W)) :
    fderiv ℝ (combinedCutMoment (normalMap W)) p ((intermediateAction W).velocity p a) = 0 := by
  rw [intermediateAction_velocity]
  exact originalVertical_tangent hp (a,0)

theorem intermediateAction_finite {p : StageAmbient ι}
    (h : CombinedCutRegular (normalMap W) lam d) (hp : p ∈ originalLevel W lam d) :
    Finite ((intermediateAction W).stabiliser p) := by
  have := stageAction_finite W h hp
  let j : (intermediateAction W).stabiliser p → (stageAction W).stabiliser p :=
    fun k => ⟨(k.val,1),k.property⟩
  exact Finite.of_injective j fun _ _ he => Subtype.ext (congrArg (fun g => g.val.1) he)

theorem intermediateExp_injective {p : StageAmbient ι}
    (h : CombinedCutRegular (normalMap W) lam d) (hp : p ∈ originalLevel W lam d) :
    Function.Injective ((intermediateAction W).velocity p) := by
  intro a b he
  rw [intermediateAction_velocity,intermediateAction_velocity,
    ← stageExp_fderiv,← stageExp_fderiv] at he
  exact congrArg Prod.fst (stageExp_injective W h hp he)

theorem firstStage_intermediate_eq (p q : originalLevel W lam d) :
    firstStage W p = firstStage W q ↔
      ∃ k, (intermediateAction W).act k p.val = q.val :=
  firstStage_eq W p q

theorem rotatedLevel_topology (lam : ι → ℤ) (d : ℝ) :
    T2Space (rotatedLevel W lam d) ∧ SecondCountableTopology (rotatedLevel W lam d) := by
  have := (hyperOrbit_topology W lam).1
  exact ⟨inferInstance,(firstStage_isOpenQuotientMap W).secondCountableTopology⟩

/-- Compared with the simultaneous cut, we still have the circle
direction, since we impose no angular coordinate for it. -/
theorem intermediate_dimension {p : StageAmbient ι} (hi : Function.Injective (normalMap W))
    (B : StageAmbient ι →L[ℝ] hyperLie (normalMap W))
    (ho : Function.Surjective (fderiv ℝ (fun x => (combinedCutMoment (normalMap W) x, B x)) p)) :
    Module.finrank ℝ (fderiv ℝ (fun x => (combinedCutMoment (normalMap W) x, B x)) p).ker =
      4 * Fintype.card σ + 1 := by
  have hr := (normalMap W).range.finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Module.finrank_pi] at hr
  have hl : Module.finrank ℝ (hyperLie (normalMap W)) =
      Module.finrank ℝ ((ι → ℝ) ⧸ (normalMap W).range) := by
    let V := hyperLie (normalMap W)
    have e := (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] V →L[ℝ] ℝ).finrank_eq
    exact ((show Module.finrank ℝ (V →ₗ[ℝ] ℝ) = Module.finrank ℝ V from
      Subspace.dual_finrank_eq).symm.trans e).trans
        (hyperDualEquiv (normalMap W)).toLinearEquiv.finrank_eq.symm
  let D := fderiv ℝ (fun x => (combinedCutMoment (normalMap W) x, B x)) p
  have h := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ho,finrank_top] at h
  simp only [Module.finrank_prod,Module.finrank_pi_fintype,Complex.finrank_real_complex,
    hl,Module.finrank_self,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  change Module.finrank ℝ D.toLinearMap.ker = _
  omega

end Cutting.Degeneration.Transport

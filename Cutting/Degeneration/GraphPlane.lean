module

public import Cutting.Degeneration.CutBalanceRange
public import Cutting.Degeneration.WallTangents
public import Cutting.Degeneration.LinearPlot
import Mathlib.Tactic.Ring

/-!
# Realising tangent vectors on one plot

Linearise the joint graph map at a regular point. Restrict its
normal coordinates to those changes of the right hand side
which vary only the balance inside its prescribed affine space.
The derivative of the resulting plot sees every such velocity.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ σ : Type} [Fintype ι] [Fintype κ]
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {W : σ → ι → ℤ}
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {d t : ℝ} {p v : Ambient ι κ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def balanceChange (κ : Type) (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    (σ → ℝ) →ₗ[ℝ] Equations ι κ × ℂ where
  toFun a := ((0,0,U a,0),0)
  map_add' := by intros; simp [Prod.mk_add_mk]
  map_smul' := by intros; simp [Prod.smul_mk]

def graphPlane (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (L : Axis κ →L[ℂ] (ι → ℂ)) (x : Graph ι κ) : Submodule ℝ (Graph ι κ) :=
  (LinearMap.range (balanceChange κ U)).comap (fderiv ℝ (systemMap L) x).toLinearMap

theorem graphPlane_mem (hL : Function.Injective L) (hv : FamilyVelocity L p v)
    (ht : v.1 = 0) (hd : fderiv ℝ amount p v = 0)
    (hb : ∃ a, U a = fderiv ℝ balance p v) :
    ∃ V : graphPlane U L (graphLift hL p), V.val.1 = v := by
  obtain ⟨V,hV,hv'⟩ := wall_lift_velocity hL hv
  obtain ⟨a,ha⟩ := hb
  refine ⟨⟨V,a,?_⟩,hv'⟩
  change ((0,0,U a,0),0) = fderiv ℝ (systemMap L) (graphLift hL p) V
  rw [systemMap_fderiv]
  rw [wallD_apply] at hV
  have h₁ := congrArg Prod.fst hV
  have h₂ := congrArg Prod.snd hV
  unfold differential
  refine Prod.ext (Prod.ext h₁.symm (Prod.ext h₂.symm (Prod.ext ?_ ?_))) ?_
  · rw [show (graphLift hL p).1 = p from rfl,hv',ha]
    exact funext fun i => balance_fderiv p v i
  · rw [show (graphLift hL p).1 = p from rfl,hv']
    exact hd.symm.trans (amount_fderiv p v)
  · exact ((congrArg Prod.fst hv').trans ht).symm

private theorem graphPlane_level (hL : Function.Injective L)
    (a : cutLocus L (affineBalances U lam) d t)
    {z : Graph ι κ} (u : σ → ℝ)
    (he : systemMap L z = systemMap L (graphLift hL a.val) + balanceChange κ U u) :
    z.1 ∈ cutLocus L (affineBalances U lam) d t := by
  have hg : (systemMap L (graphLift hL a.val)).1 = (0,0,balance a.val,d) :=
    attach_joint (decoder_exists hL).choose_spec a.property.1.1
  have hz : z ∈ graphJoint L (balance a.val + U u) d := by
    change (systemMap L z).1 = _
    rw [he,Prod.fst_add,hg]
    change (0,0,balance a.val,d) + (0,0,U u,0) = _
    simp [Prod.mk_add_mk]
  have hj := (forget_joint (decoder_exists hL).choose_spec hz).1
  have ht : z.1.1 = (t : ℂ) := by
    have hh := congrArg Prod.snd he
    change z.1.1 = a.val.1 + 0 at hh
    rw [hh,add_zero]
    exact a.property.1.2
  refine ⟨⟨?_,ht⟩,?_⟩
  · rw [hj.2.1]; exact hj
  obtain ⟨w,hw⟩ := a.property.2
  rw [hj.2.1,← hw]
  exact ⟨w+u,funext fun i => by simp [add_right_comm]⟩

theorem graphPlane_plot (hL : Function.Injective L)
    (a : cutLocus L (affineBalances U lam) d t) (hr : RegularLevel (balance a.val) d) :
    let S := graphPlane U L (graphLift hL a.val)
    ∃ q : S → cutLocus L (affineBalances U lam) d t, q 0 = a ∧
      ContDiffAt ℝ ∞ (fun y => (q y).val) 0 ∧
      ∀ v : S, fderiv ℝ (fun y => (q y).val) 0 v = v.val.1 := by
  classical
  intro S
  let x := graphLift hL a.val
  have hg : x ∈ graphJoint L (balance a.val) d :=
    attach_joint (decoder_exists hL).choose_spec a.property.1.1
  obtain ⟨he,ht,_⟩ := (graphJoint_iff _).mp hg
  have hs := joint_surjective (x := x) hr a.property.1.1 he ht
  obtain ⟨g,hg₀,hg',hd,hg''⟩ := linear_plot (systemMap_smooth L) x hs
  let i := S.subtypeL
  have hi : i 0 = 0 := map_zero _
  let f := fun y : S => (g (i y)).1
  have hmem : ∀ᶠ y in 𝓝 (0 : S), f y ∈ cutLocus L (affineBalances U lam) d t := by
    have h' : ∀ᶠ y in 𝓝 (0 : S), systemMap L (g (i y)) =
        systemMap L x + fderiv ℝ (systemMap L) x (i y) :=
      i.continuous.continuousAt.eventually (by rw [hi]; exact hg'')
    filter_upwards [h'] with y hy
    obtain ⟨u,hu⟩ := y.property
    exact graphPlane_level hL a u (hy.trans (congrArg (systemMap L x + ·) hu.symm))
  let q := fun y => if h : f y ∈ cutLocus L (affineBalances U lam) d t then
    (⟨f y,h⟩ : cutLocus L (affineBalances U lam) d t) else a
  have ha : (fun y => (q y).val) =ᶠ[𝓝 0] f :=
    hmem.mono fun y hy => by simp only [q,dite_eq_left hy]
  have hc : ContDiffAt ℝ ∞ g (i 0) := by rwa [hi]
  refine ⟨q,Subtype.ext (ha.self_of_nhds.trans ?_),
    (hc.comp 0 i.contDiff.contDiffAt).fst.congr_of_eventuallyEq ha,?_⟩
  · change (g (i 0)).1 = a.val
    rw [hi,hg₀]
    rfl
  intro w
  rw [ha.fderiv_eq (𝕜 := ℝ)]
  have h := ((hc.differentiableAt (by simp)).hasFDerivAt.comp 0 i.hasFDerivAt).fst
  exact (DFunLike.congr_fun h.fderiv w).trans
    (congrArg Prod.fst (show fderiv ℝ g (i 0) (i w) = w.val by rw [hi,hd]; rfl))

end Cutting.Degeneration.Transport

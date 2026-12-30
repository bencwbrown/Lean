module

public import Cutting.Degeneration.GraphPlane
public import Cutting.Degeneration.CutPolytopeImage
public import Cutting.Degeneration.OpenCut
public import Cutting.Degeneration.ResidualCritical

/-!
# Moving the residual moment through a prescribed orbit

Keep the parameter, the complex equations and the cutting moment fixed.
A right inverse to the joint differential makes the residual label a
local coordinate through every representative of a regular fibre.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ σ : Type} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d t : ℝ}
  {K : Subgroup (ι → Circle)} {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ}
  {W : σ → ι → ℤ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000


open Cutting.Hypertoric
local notation "Δ" => (affineBalances U lam)
local notation "M" => (cutLocus L Δ d t)
local notation "Y" => (CutOrbit L Δ d t K)

/-- The residual real moment, with the origin specified by the lift. -/
def residualMoment (lam : ι → ℤ) (hU : Function.Injective U) (K : Subgroup (ι → Circle))
    (y : CutOrbit L (affineBalances U lam) d t K) : σ → ℝ :=
  residualLabel lam hU (cutBalance K y)

variable (hU : Function.Injective U)

theorem residualMoment_balance (y : Y) :
    (fun i => U (residualMoment lam hU K y) i + (lam i : ℝ)) = cutBalance K y := by
  obtain ⟨a,rfl⟩ := cutMk_surjective K y
  obtain ⟨x,hx⟩ := a.property.2
  rw [residualMoment,cutBalance_mk,← hx,residualLabel_apply]

theorem residualMoment_image (L : Axis κ →L[ℂ] (ι → ℂ)) (lam : ι → ℤ)
    (K : Subgroup (ι → Circle)) (d t : ℝ) :
    Set.range (residualMoment (L := L) (d := d) (t := t) lam hU K) =
      {x | realSlack (fun i => U x i + (lam i : ℝ)) ≤ d} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    simp only [mem_ofPred_eq,residualMoment_balance]
    obtain ⟨a,rfl⟩ := cutMk_surjective K y
    obtain ⟨⟨⟨b,hb,ht⟩,hm⟩,ha⟩ := a.property.1
    exact (graph_fibre_nonempty_iff L _ d t).mp
      ⟨(a.val,b),(graphJoint_iff _).mpr ⟨hb,(link_zero_iff _).mpr ht,hm⟩,ha⟩
  · intro hx
    let ℓ := fun i => U x i + (lam i : ℝ)
    let p : levelAt L ℓ d t := ⟨_,corePoint_levelAt L hx t⟩
    refine ⟨cutMk K (cutInclusion (A := affineBalances U lam) ⟨x,rfl⟩ p),?_⟩
    change residualLabel lam hU (balance p.val) = _
    rw [p.property.1.2.1]
    exact residualLabel_apply lam hU x

variable [Fintype σ]

/-- A smooth local section over a neighbourhood of the residual value,
with the prescribed base point. No restriction to the open torus orbit. -/
theorem residual_section (hL : Function.Injective L) (K : Subgroup (ι → Circle))
    (a : M) (x : σ → ℝ) (hx : residualMoment lam hU K (cutMk K a) = x)
    (hr : RegularLevel (balance a.val) d) :
    ∃ p : (σ → ℝ) → M, p x = a ∧ ContDiffAt ℝ ∞ (fun z => (p z).val) x ∧
      ∀ᶠ z in 𝓝 x, residualMoment lam hU K (cutMk K (p z)) = z := by
  classical
  let b := graphLift hL a.val
  have hg : b ∈ graphJoint L (balance a.val) d :=
    attach_joint (decoder_exists hL).choose_spec a.property.1.1
  obtain ⟨he,ht,_⟩ := (graphJoint_iff _).mp hg
  have hs := joint_surjective (x := b) hr a.property.1.1 he ht
  obtain ⟨g,hg₀,hg',_,hg''⟩ := linear_plot (systemMap_smooth L) b hs
  let D := fderiv ℝ (systemMap L) b
  obtain ⟨R,hR⟩ := D.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let r := (R.comp (balanceChange κ U)).toContinuousLinearMap
  let i := fun z => r (z - x)
  have hi : ContDiff ℝ ∞ i := r.contDiff.comp (contDiff_id.sub contDiff_const)
  have hi₀ : i x = 0 := by simp [i]
  let f := fun z => (g (i z)).1
  have hf : f x = a.val := by unfold f; rw [hi₀,hg₀]; rfl
  have hbx : (fun j => U x j + (lam j : ℝ)) = balance a.val := by
    rw [← hx,residualMoment_balance,cutBalance_mk]
  have hh : ∀ᶠ z in 𝓝 x, f z ∈ M ∧ balance (f z) = (fun j => U z j + (lam j : ℝ)) := by
    have hv : ∀ᶠ z in 𝓝 x, systemMap L (g (i z)) = systemMap L b + D (i z) :=
      hi.continuous.continuousAt.eventually (by rw [hi₀]; exact hg'')
    filter_upwards [hv] with z hz
    have hD : D (i z) = ((0,0,U (z-x),0),0) := DFunLike.congr_fun hR (balanceChange κ U (z-x))
    have hb : balance a.val + U (z-x) = (fun j => U z j + (lam j : ℝ)) := by
      rw [← hbx,map_sub]
      funext j
      simp [add_comm,add_left_comm,add_assoc,sub_eq_add_neg]
    rw [hD] at hz
    have hj : g (i z) ∈ graphJoint L (fun j => U z j + (lam j : ℝ)) d := by
      change (systemMap L (g (i z))).1 = _
      have h₁ : (systemMap L b).1 = (0,0,balance a.val,d) := hg
      rw [hz,Prod.fst_add,h₁]
      simp only [Prod.mk_add_mk,add_zero,hb]
    have ht' : (f z).1 = (t : ℂ) := by
      have h := congrArg Prod.snd hz
      change (f z).1 = a.val.1 + 0 at h
      rw [h,add_zero,a.property.1.2]
    have hp := (forget_joint (decoder_exists hL).choose_spec hj).1
    have hbal : balance (f z) = (fun j => U z j + (lam j : ℝ)) := hp.2.1
    refine ⟨⟨⟨?_,ht'⟩,z,hbal.symm⟩,hbal⟩
    rw [hbal]
    exact hp
  let p := fun z => if h : f z ∈ M then (⟨f z,h⟩ : M) else a
  have hp : (fun z => (p z).val) =ᶠ[𝓝 x] f :=
    hh.mono fun z hz => by simp only [p,dite_eq_left hz.1]
  have hc : ContDiffAt ℝ ∞ g (i x) := by rwa [hi₀]
  refine ⟨p,Subtype.ext (hp.self_of_nhds.trans hf),
    (hc.comp x hi.contDiffAt).fst.congr_of_eventuallyEq hp,?_⟩
  filter_upwards [hp,hh] with z hz hh'
  change (p z).val = f z at hz
  rw [residualMoment,cutBalance_mk,hz,hh'.2,residualLabel_apply]

end Cutting.Degeneration.Transport

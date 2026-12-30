module

public import Cutting.Degeneration.GraphPlane

/-!
# Retraction onto the real level

In submersion coordinates the constraint is affine. Project the equation
coordinates onto the allowed changes of balance and keep the remaining
coordinates fixed. The graph decoder removes the auxiliary variables.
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

theorem affine_retraction {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} (hg : ContDiff ℝ ∞ g) (x : E) (hs : Function.Surjective (fderiv ℝ g x))
    (S : Submodule ℝ F) :
    ∃ r : E → E, r x = x ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y ∧
      (g (r y) - g x ∈ S) ∧ (g y - g x ∈ S → r y = y) := by
  obtain ⟨T,hT⟩ := S.exists_isCompl
  let P := (S.projectionOnto T hT).toContinuousLinearMap
  obtain ⟨φ,hx,hφ,hf,hi⟩ := regularNormal hg x hs
  let b := fun y => (g x + S.subtypeL (P (g y - g x)), (φ y).2)
  have hb (y) (hy : y ∈ φ.source) (he : g y - g x ∈ S) : b y = φ y := by
    refine Prod.ext ?_ rfl
    have hp : S.subtypeL (P (g y - g x)) = g y - g x :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hT he)
    change g x + S.subtypeL (P (g y - g x)) = (φ y).1
    rw [hp,add_sub_cancel,hφ _ hy]
  have hbx : b x = φ x := hb x hx (by simp)
  have hd : ContDiffOn ℝ ∞ b φ.source :=
    (contDiffOn_const.add (S.subtypeL.contDiff.comp_contDiffOn
      (P.contDiff.comp_contDiffOn (hg.contDiffOn.sub contDiffOn_const)))).prodMk hf.snd
  have ht : b x ∈ φ.target := hbx.symm ▸ φ.map_source hx
  refine ⟨φ.symm ∘ b,by rw [Function.comp_apply,hbx,φ.left_inv hx],?_⟩
  filter_upwards [φ.open_source.mem_nhds hx,
    (hd.continuousOn.continuousAt (φ.open_source.mem_nhds hx)).eventually
      (φ.open_target.eventually_mem ht)] with y hy hy'
  refine ⟨(hi.contDiffAt (φ.open_target.mem_nhds hy')).comp y
    (hd.contDiffAt (φ.open_source.mem_nhds hy)),?_,fun he => ?_⟩
  · rw [Function.comp_apply,← hφ _ (φ.map_target hy'),φ.right_inv hy']
    change g x + S.subtypeL (P (g y - g x)) - g x ∈ S
    rw [add_sub_cancel_left]
    exact (P _).property
  rw [Function.comp_apply,hb y hy he,φ.left_inv hy]

theorem level_retraction (hL : Function.Injective L)
    (a : cutLocus L (affineBalances U lam) d t) (hr : RegularLevel (balance a.val) d) :
    ∃ r : Ambient ι κ → Ambient ι κ, r a.val = a.val ∧
      ∀ᶠ p in 𝓝 a.val, ContDiffAt ℝ ∞ r p ∧ r p ∈ cutLocus L (affineBalances U lam) d t ∧
        (p ∈ cutLocus L (affineBalances U lam) d t → r p = p) := by
  let x := graphLift hL a.val
  let S := LinearMap.range (balanceChange κ U)
  let G := systemMap L
  have hg : x ∈ graphJoint L (balance a.val) d :=
    attach_joint (decoder_exists hL).choose_spec a.property.1.1
  obtain ⟨he,ht,_⟩ := (graphJoint_iff _).mp hg
  have hs := joint_surjective (x := x) hr a.property.1.1 he ht
  obtain ⟨r,hx,h⟩ := affine_retraction (systemMap_smooth L) x hs S
  have hx' : G x = ((0,0,balance a.val,d),(t : ℂ)) := Prod.ext hg a.property.1.2
  obtain ⟨v,hv⟩ := a.property.2
  refine ⟨fun y => (r (graphLift hL y)).1,congrArg Prod.fst hx,?_⟩
  filter_upwards [(graphLift_smooth hL).continuous.continuousAt.eventually h] with p hp
  refine ⟨(hp.1.comp p (graphLift_smooth hL).contDiffAt).fst,?_,fun hm => ?_⟩
  · let z := r (graphLift hL p)
    obtain ⟨u,hu⟩ := hp.2.1
    have hz : G z = G x + balanceChange κ U u := by
      rw [hu]; exact (add_sub_cancel _ _).symm
    have hj : z ∈ graphJoint L (balance a.val + U u) d := by
      change (G z).1 = _
      rw [hz,hx']
      change (0,0,balance a.val,d) + (0,0,U u,0) = _
      simp [Prod.mk_add_mk]
    have hh := (forget_joint (decoder_exists hL).choose_spec hj).1
    have htime : z.1.1 = (t : ℂ) := by
      rw [hx'] at hz
      exact (congrArg Prod.snd hz).trans (add_zero _)
    change z.1 ∈ cutLocus L _ _ _
    refine ⟨⟨?_,htime⟩,?_⟩
    · rw [hh.2.1]; exact hh
    rw [hh.2.1,← hv]
    exact ⟨v+u,funext fun i => by simp [add_right_comm]⟩
  have hg' : G (graphLift hL p) = ((0,0,balance p,d),(t : ℂ)) :=
    Prod.ext (attach_joint (decoder_exists hL).choose_spec hm.1.1) hm.1.2
  obtain ⟨w,hw⟩ := hm.2
  apply congrArg Prod.fst (hp.2.2 _)
  refine ⟨w-v,?_⟩
  change ((0,0,U (w-v),0),0) = G (graphLift hL p) - G x
  rw [hg',hx',← hw,← hv,map_sub]
  simp only [Prod.mk_sub_mk,sub_self]
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i =>
    (add_sub_add_right_eq_sub _ _ _).symm) rfl))) rfl

end Cutting.Degeneration.Transport

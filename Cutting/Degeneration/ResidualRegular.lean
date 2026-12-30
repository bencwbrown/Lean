module

public import Cutting.Degeneration.ResidualSection

/-!
# Regular residual values in the image

On the full orbit space use curves admitting a smooth local lift. We can
test their velocities at any representative since a fixed group element
moves one lift to another. This definition makes sense before choosing
an atlas and does not presuppose any inequality on the residual label.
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

/-- Every target velocity is realised at every point over x by a
curve smooth in representatives. We explicitly require attainment. -/
def ResidualRegular (L : Axis κ →L[ℂ] (ι → ℂ)) (lam : ι → ℤ)
    (hU : Function.Injective U) (K : Subgroup (ι → Circle)) (d t : ℝ) (x : σ → ℝ) : Prop :=
  x ∈ Set.range (residualMoment (L := L) (d := d) (t := t) lam hU K) ∧
  ∀ y : CutOrbit L (affineBalances U lam) d t K, residualMoment lam hU K y = x →
    ∀ u : σ → ℝ, ∃ p : ℝ → cutLocus L (affineBalances U lam) d t,
      cutMk K (p 0) = y ∧ ContDiffAt ℝ ∞ (fun s => (p s).val) 0 ∧
      HasDerivAt (fun s => residualMoment lam hU K (cutMk K (p s))) u 0

variable {hU : Function.Injective U} {x : σ → ℝ}

theorem balance_contDiff : ContDiff ℝ ∞ (balance (ι := ι) (κ := κ)) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold balance
  exact (coordMoment_contDiff.comp (by fun_prop)).sub (coordMoment_contDiff.comp (by fun_prop))

variable [Fintype σ]

theorem ResidualRegular.velocity (h : ResidualRegular L lam hU K d t x) (a : M)
    (hx : residualMoment lam hU K (cutMk K a) = x) (u : σ → ℝ) :
    ∃ v : Ambient ι κ, fderiv ℝ amount a.val v = 0 ∧ fderiv ℝ balance a.val v = U u := by
  obtain ⟨p,hp,hs,hd⟩ := h.2 _ hx u
  obtain ⟨g,R,hg,hR,hπ⟩ := cut_move K (p 0) a hp
  let q := fun s => (g (p s)).val
  have hq : q 0 = a.val := congrArg Subtype.val hg
  have hq' : DifferentiableAt ℝ q 0 := by
    have he : q = R ∘ (fun s => (p s).val) := funext fun s => hR (p s)
    rw [he]
    exact R.differentiableAt.comp 0 (hs.differentiableAt (by simp))
  refine ⟨deriv q 0,?_,?_⟩
  · have ha := (amount_smooth.differentiable (by simp) a.val).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hq'.hasDerivAt hq.symm
    exact ha.unique ((hasDerivAt_const (0 : ℝ) d).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (g (p s)).property.1.1.2.2))
  · have hb := (balance_contDiff.differentiable (by simp) a.val).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hq'.hasDerivAt hq.symm
    have he := (U.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd).add_const
      (fun i => (lam i : ℝ))
    refine hb.unique (he.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    change cutBalance K (cutMk K (g (p s))) =
      (fun i => U (residualMoment lam hU K (cutMk K (p s))) i + (lam i : ℝ))
    rw [hπ,residualMoment_balance]

theorem ResidualRegular.level (h : ResidualRegular L lam hU K d t x)
    (hd : 0 < d) (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hnormal : ∀ i, ∃ v, U v i ≠ 0) :
    RegularLevel (fun i => U x i + (lam i : ℝ)) d := by
  have hx := h.1
  rw [residualMoment_image] at hx
  apply regularLevel_of_residual_differential (L := L) (t := t) hd hne hnormal hx
  intro p
  apply h.velocity (cutInclusion (A := affineBalances U lam) ⟨x,rfl⟩ p)
  change residualLabel lam hU (balance p.val) = _
  rw [p.property.1.2.1,residualLabel_apply]

/-- The criterion holds for the whole family, including both endpoints. -/
theorem residualRegular_iff (hL : Function.Injective L) (hU : Function.Injective U)
    (lam : ι → ℤ) (K : Subgroup (ι → Circle)) (t : ℝ)
    (hd : 0 < d) (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hnormal : ∀ i, ∃ v, U v i ≠ 0) (x : σ → ℝ) :
    ResidualRegular L lam hU K d t x ↔ RegularLevel (fun i => U x i + (lam i : ℝ)) d := by
  refine ⟨fun h => h.level hd hne hnormal,fun hr => ⟨?_,?_⟩⟩
  · rw [residualMoment_image]
    exact hr.1.le
  rintro y hy u
  obtain ⟨a,rfl⟩ := cutMk_surjective K y
  have ha : RegularLevel (balance a.val) d := by
    rw [← cutBalance_mk K,← residualMoment_balance hU,hy]
    exact hr
  obtain ⟨p,hp,hs,he⟩ := residual_section hU hL K a x hy ha
  let l := fun s : ℝ => x + s • u
  have hl : HasDerivAt l u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x)
  have h₀ : l 0 = x := by simp [l]
  have hc : ContDiffAt ℝ ∞ (fun z => (p z).val) (l 0) := by rwa [h₀]
  have hv : ∀ᶠ z in 𝓝 (l 0), residualMoment lam hU K (cutMk K (p z)) = z := by rwa [h₀]
  exact ⟨p ∘ l,by rw [Function.comp_apply,h₀,hp],
    hc.comp 0 (show ContDiffAt ℝ ∞ l 0 by unfold l; fun_prop),
    hl.congr_of_eventuallyEq (hl.continuousAt.eventually hv)⟩

end Cutting.Degeneration.Transport

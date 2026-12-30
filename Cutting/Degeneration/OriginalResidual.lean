module

public import Cutting.Degeneration.OriginalBalance
public import Cutting.Degeneration.OriginalCutLevel
public import Cutting.Degeneration.ResidualSection

/-!
# Testing residual regularity on the original moment equations

Over a regular residual label the section of the family at parameter
one gives a smooth local section through each point of the original
cut level. Differentiate it to lift an arbitrary residual velocity.
In the other direction, projecting the joint differential onto its
cutting component suffices for the obstruction at the extended core.
-/

@[expose] public noncomputable section

open Filter Topology Cutting.Hypertoric
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ σ : Type} [Fintype ι] [Fintype κ]
    {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {L : Axis κ →L[ℂ] (ι → ℂ)}
    {lam : ι → ℤ} {d : ℝ} {x : σ → ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem originalBalance_bound {p : ((ι → ℂ) × (ι → ℂ)) × ℂ}
    (hp : combinedCutMoment U p = ((U.range.mkQ (fun i => (lam i : ℝ)), 0, 0), d)) :
    realSlack (originalBalance p) ≤ d := by
  have ha : fibreRotationMoment p.1 + coordMoment p.2 = d := congrArg Prod.snd hp
  rw [← ha]
  exact (realSlack_le_sum (a := fun i => coordMoment (p.1.1 i))
    (b := fun i => coordMoment (p.1.2 i)) (fun _ => coordMoment_nonneg _)
    (fun _ => coordMoment_nonneg _)).trans (le_add_of_nonneg_right (coordMoment_nonneg _))

variable (e : (σ → ℂ) ≃ₗ[ℂ] Axis κ)
    (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (U v i : ℂ))

include he

theorem OriginalResidualRegular.level (h : OriginalResidualRegular U lam d x)
    (hd : 0 < d) (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hnormal : ∀ i, ∃ v, U v i ≠ 0) :
    RegularLevel (fun i => U x i + (lam i : ℝ)) d := by
  obtain ⟨b,hb,hx⟩ := h.1
  have hs := originalBalance_bound hb
  rw [hx] at hs
  apply regularLevel_of_residual_differential (L := L) (t := 1) hd hne hnormal hs
  intro a u
  have ha := (cutInclusion (A := affineBalances U lam) ⟨x,rfl⟩ a).property
  have hp := ((originalCutLevel_iff e he lam d a.val).mp ha).2.2
  obtain ⟨v,hv,hb⟩ := h.2 _ hp a.property.1.2.1 u
  refine ⟨(0,v.1.1,v.1.2,0,v.2),?_,?_⟩
  · rw [combinedCutMoment_fderiv] at hv
    have hc := congrArg Prod.snd hv
    rw [amount_fderiv]
    simp only [Prod.snd_zero,fibreRotationMoment_fderiv,coordMoment_dot] at hc
    simpa [amountVelocity,dot] using hc
  · funext i
    rw [balance_fderiv,← hb,originalBalance_fderiv]

variable [Fintype σ]

theorem originalResidualRegular_iff (hL : Function.Injective L) (hU : Function.Injective U)
    (lam : ι → ℤ) (hd : 0 < d) (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hnormal : ∀ i, ∃ v, U v i ≠ 0) (x : σ → ℝ) :
    OriginalResidualRegular U lam d x ↔
      RegularLevel (fun i => U x i + (lam i : ℝ)) d := by
  refine ⟨fun h => OriginalResidualRegular.level e he h hd hne hnormal,
    fun hr => ⟨?_,?_⟩⟩
  · let z : levelAt L (fun i => U x i + (lam i : ℝ)) d 1 :=
      ⟨_,corePoint_levelAt L hr.1.le 1⟩
    have ha := (cutInclusion (A := affineBalances U lam) ⟨x,rfl⟩ z).property
    exact ⟨_,((originalCutLevel_iff e he lam d z.val).mp ha).2.2,z.property.1.2.1⟩
  intro p hp hx u
  let a : cutLocus L (affineBalances U lam) d 1 :=
    ⟨_,(combinedCutMoment_iff e he lam d p).mp hp⟩
  let K : Subgroup (ι → Circle) := ⊥
  have hb : balance a.val = (fun i => U x i + (lam i : ℝ)) := hx
  have ha : residualMoment lam hU K (cutMk K a) = x := by
    rw [residualMoment,cutBalance_mk,hb,residualLabel_apply]
  obtain ⟨q,hq,hs,heq⟩ := residual_section hU hL K a x ha (by rwa [hb])
  let f := fun z => (((q z).val.2.1,(q z).val.2.2.1),(q z).val.2.2.2.2)
  have hf : f x = p := by unfold f; rw [hq]
  have hf' : DifferentiableAt ℝ f x :=
    ((hs.snd.fst.prodMk hs.snd.snd.fst).prodMk hs.snd.snd.snd.snd).differentiableAt (by simp)
  refine ⟨fderiv ℝ f x u,?_,?_⟩
  · let _ : IsClosed (U.range : Set (ι → ℝ)) := U.range.isClosed_of_finiteDimensional
    have hc : combinedCutMoment U ∘ f =
        fun _ => ((U.range.mkQ (fun i => (lam i : ℝ)), 0, 0), d) :=
      funext fun z => ((originalCutLevel_iff e he lam d _).mp (q z).property).2.2
    have hm := fderiv_comp x (combinedCutMoment_differentiable U (f x)) hf'
    rw [hc,hf,fderiv_const_apply] at hm
    exact DFunLike.congr_fun hm.symm u
  · have he' : (fun z => U z + (fun i => (lam i : ℝ))) =ᶠ[𝓝 x] originalBalance ∘ f := by
      filter_upwards [heq] with z hz
      change (fun i => U z i + (lam i : ℝ)) = balance (q z).val
      rw [← hz,residualMoment_balance,cutBalance_mk,hz]
    have hu := (U.toContinuousLinearMap.hasFDerivAt (x := x)).add_const
      (fun i => (lam i : ℝ))
    have hm := fderiv_comp x (originalBalance_smooth.differentiable (by simp) (f x)) hf'
    rw [hf,← he'.fderiv_eq] at hm
    erw [hu.fderiv] at hm
    exact DFunLike.congr_fun hm.symm u

end Cutting.Degeneration.Transport

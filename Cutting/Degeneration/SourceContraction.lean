module

public import Cutting.Degeneration.RegularTurn
public import Cutting.Degeneration.CommonMoments
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Hamiltonian identities across different residual levels

In every smooth family of representatives we differentiate the actual
transport. Its symplectic lift sends the velocity of the conjugated
circle back to the central rotation vector. The identity can therefore
be tested on vectors that change the balance as well as on vectors
tangent to a single reduction.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} (hL : Function.Injective L) (d : ℝ)

def sourceVelocity (x : regularLocus L d 1) (r : ι → ℝ) (a : Option κ → ℝ) :=
  deriv (fun t => (regularTurn hL d (centralTime r a t) x).val) 0

theorem sourceVelocity_deriv (x : regularLocus L d 1) (r : ι → ℝ) (a : Option κ → ℝ) :
    HasDerivAt (fun t => (regularTurn hL d (centralTime r a t) x).val)
      (sourceVelocity hL d x r a) 0 :=
  ((regularTurn_time_smooth hL d r a x).contDiffAt.differentiableAt (by simp)).hasDerivAt

private theorem orbit_zero (x : regularLocus L d 1) (r : ι → ℝ) (a : Option κ → ℝ) :
    regularTurn hL d (centralTime r a 0) x = x := by
  apply (transfer hL d).injective
  apply Subtype.ext
  rw [transfer_regularTurn]
  simp [centralTurnAmbient]

private theorem lift_generator {x : regularLocus L d 1} {P Q : Ambient ι κ → Ambient ι κ}
    (hl : SymplecticLift L (balance x.val) ((1:ℝ)-0) (transfer hL d) x P Q)
    (r : ι → ℝ) (a : Option κ → ℝ) :
    FamilyVelocity L x.val (sourceVelocity hL d x r a) ∧
    (sourceVelocity hL d x r a).1 = 0 ∧
    fderiv ℝ P x.val (sourceVelocity hL d x r a) =
      centralVelocity (transfer hL d x).val r a := by
  let g := fun t => regularTurn hL d (centralTime r a t) x
  have h0 : g 0 = x := orbit_zero hL d x r a
  have hd : HasDerivAt (fun t => (g t).val) (sourceVelocity hL d x r a) 0 :=
    sourceVelocity_deriv hL d x r a
  refine ⟨⟨_,congrArg Subtype.val h0,hd,Eventually.of_forall fun t =>
    (g t).property.1.1.1⟩,?_,?_⟩
  · have hp : HasDerivAt (fun t => (g t).val.1) (sourceVelocity hL d x r a).1 0 :=
      (ContinuousLinearMap.fst ℝ ℂ ((ι → ℂ) × (ι → ℂ) × (κ → ℂ) × ℂ)).hasFDerivAt
        |>.comp_hasDerivAt 0 hd
    exact hp.unique ((hasDerivAt_const 0 ((1 : ℝ) : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (g t).property.1.2))
  · have hc : ContinuousAt g 0 :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hd.continuousAt
    have hg : Tendsto g (𝓝 0) (𝓝 x) := by rw [← h0]; exact hc
    have hp := (hl.forward.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hd (congrArg Subtype.val h0.symm)
    apply hp.unique
    apply (centralTurn_deriv (transfer hL d x).val r a).congr_of_eventuallyEq
    filter_upwards [hg.eventually hl.agrees] with t ht
    exact ht.trans (transfer_regularTurn hL d (centralTime r a t) x)

theorem source_isotropic (x : regularLocus L d 1) (r : ι → ℝ) (a : Option κ → ℝ)
    (s : ι → ℝ) (b : Option κ → ℝ) :
    flatForm ι κ ![sourceVelocity hL d x r a,sourceVelocity hL d x s b] = 0 := by
  obtain ⟨P,Q,hl⟩ := regularLocus_symplectic hL d (s := 1) (r := 0)
    ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ x
  obtain ⟨hu,hu',he⟩ := lift_generator hL d hl r a
  obtain ⟨hv,hv',he'⟩ := lift_generator hL d hl s b
  rw [← (hl.symplectic _ _ hu hv hu' hv').2.2,he,he',central_isotropic]

theorem source_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (g : E → regularLocus L d 1)
    (hg : ContDiffAt ℝ ∞ (fun y => (g y).val) x)
    (v : E) (r : ι → ℝ) (a : Option κ → ℝ) :
    flatForm ι κ ![fderiv ℝ (fun y => (g y).val) x v,sourceVelocity hL d (g x) r a] =
      (∑ i, r i * (fderiv ℝ (commonMoments hL d ∘ g) x v).1 i) +
        ∑ j, a j * (fderiv ℝ (commonMoments hL d ∘ g) x v).2 j := by
  obtain ⟨P,Q,hl⟩ := regularLocus_symplectic hL d (s := 1) (r := 0)
    ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ (g x)
  obtain ⟨hu,hu',he⟩ := lift_generator hL d hl r a
  let p := fun y => (g y).val
  let q := fun y => (transfer hL d (g y)).val
  have hd : DifferentiableAt ℝ p x := hg.differentiableAt (by simp)
  have hv := familyVelocity_of_fderiv (L := L) hd
    (Eventually.of_forall fun y => (g y).property.1.1.1) v
  have hz : (fderiv ℝ p x v).1 = 0 :=
    DFunLike.congr_fun (hd.hasFDerivAt.fst.unique
      ((hasFDerivAt_const ((1 : ℝ) : ℂ) x).congr_of_eventuallyEq
        (Eventually.of_forall fun y => (g y).property.1.2))) v
  have hc : ContinuousAt g x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hg.continuousAt
  have hq : HasFDerivAt q ((fderiv ℝ P (p x)).comp (fderiv ℝ p x)) x :=
    ((hl.forward.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp x
      hd.hasFDerivAt).congr_of_eventuallyEq ((hc.eventually hl.agrees).mono fun _ h => h.symm)
  have hb : Differentiable ℝ (balance (ι := ι) (κ := κ)) := by
    have hm := coordMoment_contDiff.differentiable (by simp)
    unfold balance
    fun_prop
  have hm : commonMoments hL d ∘ g = fun y => (balance (q y),tailMoment (q y)) :=
    funext fun y => Prod.ext (transfer_balance hL d (g y)).symm rfl
  have hM := ((hb (q x)).hasFDerivAt.comp x hq).prodMk
    (((tailMoment_smooth ι κ).differentiable (by simp) (q x)).hasFDerivAt.comp x hq)
  rw [← (hl.symplectic _ _ hv hu hz hu').2.2,he,central_contraction,hm]
  erw [hM.fderiv]
  rfl

end Cutting.Degeneration.Transport

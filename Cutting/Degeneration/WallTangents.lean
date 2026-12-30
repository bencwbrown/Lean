module

public import Cutting.Degeneration.KernelCurve
public import Cutting.Degeneration.WallRank
public import Cutting.Degeneration.FamilyVelocity
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Removing the extra graph coordinate

The decoder need only invert L on its image. Along a graph tangent it
recovers the missing velocity, even away from the zero set. This lets
us use an ordinary ambient ODE whose solutions preserve the equations.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {p v : Ambient ι κ} {x V : Graph ι κ}

def graphLift (hL : Function.Injective L) := attach (decoder_exists hL).choose

theorem graphLift_smooth (hL : Function.Injective L) :
    ContDiff ℝ ∞ (graphLift hL) := (attach_smooth _).restrict_scalars ℝ

omit [Fintype ι] [Fintype κ] in
theorem wall_zero_family (h : wallEq L x = 0) : x.1 ∈ family L :=
  ⟨x.2, sub_eq_zero.mp (congrArg Prod.fst h), (link_zero_iff x).mp (congrArg Prod.snd h)⟩

omit [Fintype κ] in
theorem graphLift_zero (hL : Function.Injective L) :
    wallEq L (graphLift hL p) = 0 ↔ p ∈ family L := by
  refine ⟨fun h => wall_zero_family h, fun h => ?_⟩
  have hr := recover (decoder_exists hL).choose_spec h
  exact Prod.ext (sub_eq_zero.mpr hr.1) ((link_zero_iff _).mpr hr.2)

theorem graphLift_tangent (hL : Function.Injective L) (hD : wallD L x V = 0) :
    fderiv ℝ (graphLift hL) x.1 V.1 = V := by
  let R := (decoder_exists hL).choose
  let P := ContinuousLinearMap.fst ℝ (Ambient ι κ) (Axis κ)
  let H := ContinuousLinearMap.snd ℝ (Ambient ι κ) (Axis κ)
  let Q := (R.restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ (ι → ℂ) (κ → ℂ))
  have he : graphLift hL ∘ P = fun z => (P z, H z + Q (wallEq L z)) := by
    funext z
    change (z.1,R (products z.1)) = (z.1,z.2 + R (products z.1 - L z.2))
    rw [map_sub, show R (L z.2) = z.2 from (decoder_exists hL).choose_spec _, add_sub_cancel]
  have ha := ((graphLift_smooth hL).differentiable (by simp) (P x)).hasFDerivAt.comp x
    P.hasFDerivAt
  have hb := (P.hasFDerivAt (x := x)).prodMk (H.hasFDerivAt.add
    (Q.hasFDerivAt.comp x ((wallEq_smooth L).differentiable (by simp) x).hasFDerivAt))
  have hu := DFunLike.congr_fun (ha.unique (by rw [he]; exact hb)) V
  change fderiv ℝ (graphLift hL) x.1 V.1 = (V.1,V.2 + Q (wallD L x V)) at hu
  rw [hD,map_zero,add_zero] at hu
  exact hu

theorem wall_velocity (hx : wallEq L x = 0) (hs : Function.Surjective (wallD L x))
    (hV : wallD L x V = 0) : FamilyVelocity L x.1 V.1 := by
  obtain ⟨c,h0,hd,hm⟩ := kernel_curve (wallEq_smooth L) hs hV
  refine ⟨Prod.fst ∘ c, congrArg Prod.fst h0, ?_, hm.mono fun _ h => wall_zero_family (h.trans hx)⟩
  exact (ContinuousLinearMap.fst ℝ (Ambient ι κ) (Axis κ)).hasFDerivAt.comp_hasDerivAt 0 hd

theorem wall_lift_velocity (hL : Function.Injective L) (hv : FamilyVelocity L p v) :
    ∃ V : Graph ι κ, wallD L (graphLift hL p) V = 0 ∧ V.1 = v := by
  obtain ⟨c,h0,hd,hm⟩ := hv
  have ha := ((graphLift_smooth hL).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h0.symm
  have hb := ((wallEq_smooth L).differentiable (by simp) (graphLift hL p)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 ha (by simp [h0])
  refine ⟨fderiv ℝ (graphLift hL) p v, ?_, ?_⟩
  · exact hb.unique ((hasDerivAt_const (0 : ℝ) (0 : (ι → ℂ) × (κ → ℂ))).congr_of_eventuallyEq
      (hm.mono fun _ h => (graphLift_zero hL).mpr h))
  · exact ((ContinuousLinearMap.fst ℝ (Ambient ι κ) (Axis κ)).hasFDerivAt.comp_hasDerivAt 0 ha).unique hd

end Cutting.Degeneration.Transport

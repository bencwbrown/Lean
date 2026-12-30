module

public import Cutting.Degeneration.WallGradient
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# An ambient extension of the normalised gradient field

On the open full-rank locus the extension has constant parameter
velocity −1. Its derivative on the defining equations vanishes
everywhere there, including off the zero fibre.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {p v : Ambient ι κ} {x V : Graph ι κ}

def wallDomain (hL : Function.Injective L) : Set (Ambient ι κ) :=
  {p | p.1 ≠ 0 ∧ Function.Surjective (wallD L (graphLift hL p))}

theorem wallDomain_open (hL : Function.Injective L) : IsOpen (wallDomain hL) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have hc := ((wallD_smooth L).continuous.comp (graphLift_smooth hL).continuous).continuousAt
    (x := p)
  exact (continuous_fst.continuousAt.eventually_ne hp.1).and
    (hc.eventually (surjective_nhds hp.2))

def wallField (hL : Function.Injective L) (p : Ambient ι κ) : Ambient ι κ :=
  let g := (wallGrad L (graphLift hL p)).1
  (-(flatMetric ι κ g g)⁻¹) • g

theorem wallField_eq {hL : Function.Injective L} (hu : p ∈ wallDomain hL)
    (hp : p ∈ family L) : wallField hL p = familyField L p := by
  simp only [wallField, wallGrad_eq hL hp hu.1 hu.2]
  rfl

theorem wallField_smooth (hL : Function.Injective L) :
    ∀ p ∈ wallDomain hL, ContDiffAt ℝ ∞ (wallField hL) p := by
  intro p hp
  have hg := ((wallGrad_smooth hL hp.2).comp p (graphLift_smooth hL).contDiffAt).fst
  have hn := ((contDiffAt_const (c := flatMetric ι κ)).clm_apply hg).clm_apply hg
  exact (hn.inv (wallGrad_pos hL hp.1 hp.2).ne').neg.smul hg

theorem wallField_parameter {hL : Function.Injective L} (hp : p ∈ wallDomain hL) :
    (wallField hL p).1 = -1 := by
  simp only [wallField, Prod.smul_fst, wallGrad_parameter hL hp.2, Complex.real_smul,
    Complex.ofReal_neg, Complex.ofReal_inv, neg_mul]
  rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (wallGrad_pos hL hp.1 hp.2).ne')]

theorem wallField_tangent {hL : Function.Injective L} (hp : p ∈ wallDomain hL) :
    fderiv ℝ (wallEq L ∘ graphLift hL) p (wallField hL p) = 0 := by
  have hd := (wallGrad_spec hL hp.2).1
  have he : fderiv ℝ (graphLift hL) p (wallGrad L (graphLift hL p)).1 =
      wallGrad L (graphLift hL p) := graphLift_tangent hL hd
  rw [fderiv_comp p ((wallEq_smooth L).differentiable (by simp) _)
    ((graphLift_smooth hL).differentiable (by simp) p), ContinuousLinearMap.comp_apply]
  unfold wallD at hd
  simp only [wallField, map_smul, he, hd, smul_zero]

end Cutting.Degeneration.Transport

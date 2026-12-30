module

public import Cutting.Degeneration.OrbitRotation
public import Cutting.Degeneration.RegularSection

/-!
# Vary a local representative and rotate it

At time zero this plot extends the original family of representatives.
Its time derivative is the transported generator, so one pullback of the
two-form tests both the chart directions and the infinitesimal action.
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

open scoped Manifold
open Manifold

variable {Q F : Type} [TopologicalSpace Q] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z : Set Q}

theorem rotating_plot (hL : Function.Injective L) {z : F}
    (p : F → cutLocus L A d 1) (hr : ∀ u, RegularLevel (balance (p u).val) d)
    (hp : ContDiffAt ℝ ∞ (fun y => (p y).val) z) (r : ι → ℝ) (b : Option κ → ℝ) :
    let P := fun y : F × ℝ => (rotatedRep hL (p y.1) (hr y.1) r b y.2).val
    ContDiffAt ℝ ∞ P (z,0) ∧ fderiv ℝ P (z,0) (0,1) =
      sourceVelocity hL d ⟨(p z).val,(p z).property.1,hr z⟩ r b := by
  intro P
  let a (u) : regularLocus L d 1 := ⟨(p u).val,(p u).property.1,hr u⟩
  have hfst : ContDiffAt ℝ ∞ ((fun u => (p u).val) ∘ (Prod.fst : F × ℝ → F)) (z,0) :=
    hp.comp (z,0) contDiffAt_fst
  have hd : ContDiffAt ℝ ∞ P (z,0) :=
    regularTurn_smooth hL d (fun y : F × ℝ => centralTime r b y.2) (fun y => a y.1)
      (fun i => ((centralTime_smooth (r i)).comp contDiff_snd).contDiffAt)
      (fun j => ((centralTime_smooth (b j)).comp contDiff_snd).contDiffAt)
      hfst
  have ht : HasDerivAt (fun t : ℝ => (z,t)) (0,1) 0 :=
    (hasDerivAt_const (0 : ℝ) z).prodMk (hasDerivAt_id' 0)
  exact ⟨hd,((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ht).unique
    (sourceVelocity_deriv hL d (a z) r b)⟩

end Cutting.Degeneration.Transport

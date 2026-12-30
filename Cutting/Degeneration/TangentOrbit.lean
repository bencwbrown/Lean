module

public import Cutting.Degeneration.TangentHamiltonian
import Mathlib.Tactic.FinCases

/-!
# Recognising the Hamiltonian field from an orbit plot

At time zero the plot parametrises the inverse chart. Its spatial
derivative therefore supplies every tangent vector. Pairing those
vectors with its time derivative determines the velocity uniquely.
-/

@[expose] public noncomputable section

open Filter Topology Set Manifold
open scoped ContDiff Manifold
namespace Cutting.Degeneration.Transport

variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]

local notation "𝓜" => 𝓘(ℝ,F)
local notation "𝓡" => 𝓘(ℝ,ℝ)
local notation "𝓟" => 𝓘(ℝ,F × ℝ)

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

theorem field_of_plot {α : TangentForm F M 2} (h : TangentSymplectic α)
    {H : M → ℝ} (hH : ContMDiff 𝓜 𝓡 ∞ H) {q : F × ℝ → M} {c : ℝ → M} {x : M}
    (hq : ContMDiffAt 𝓟 𝓜 ∞ q (chartAt F x x,0))
    (hs : ∀ᶠ z in 𝓝 (chartAt F x x), q (z,0) = (chartAt F x).symm z)
    (ht : ∀ t, q (chartAt F x x,t) = c t)
    (hp : ∀ v : F × ℝ, plotPull α q (chartAt F x x,0) ![v,(0,1)] =
      fderiv ℝ (H ∘ q) (chartAt F x x,0) v) :
    ContMDiffAt 𝓡 𝓜 ∞ c 0 ∧ mfderiv 𝓡 𝓜 c 0 (1 : ℝ) = h.field H x := by
  let e := chartAt F x
  let z := e x
  let u : F × ℝ := (z,0)
  let D : (F × ℝ) →L[ℝ] F := mfderiv 𝓟 𝓜 q u
  let s (y : F) := (y,(0 : ℝ))
  let t (a : ℝ) := (z,a)
  have hc : q ∘ t = c := funext ht
  have hq' := hq.mdifferentiableAt (by simp)
  have hq₀ : q u = x := hs.self_of_nhds.trans (e.left_inv (mem_chart_source F x))
  constructor
  · have hh : ContDiffAt ℝ ∞ t 0 := contDiffAt_const.prodMk contDiffAt_id
    rw [← hc]
    exact hq.comp 0 hh.contMDiffAt
  have Ds (v : F) : D (v,0) = v := by
    have ha := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z)
    have hs' : q ∘ s =ᶠ[𝓝 z] e.symm := hs
    have he : mfderiv 𝓜 𝓜 (q ∘ s) z = mfderiv 𝓜 𝓜 e.symm z := hs'.mfderiv_eq
    have hh := mfderivWithin_range_extChartAt_symm (I := 𝓜) (x := x)
    rw [modelWithCornersSelf_coe,range_id,mfderivWithin_univ] at hh
    have hd : mfderiv 𝓜 𝓜 e.symm z = ContinuousLinearMap.id ℝ F := hh
    erw [hd,mfderiv_comp z hq' ha.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv,ha.fderiv] at he
    exact DFunLike.congr_fun he v
  have Dt : D (0,1) = mfderiv 𝓡 𝓜 c 0 (1 : ℝ) := by
    have ha := (hasFDerivAt_const (𝕜 := ℝ) z (0 : ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ))
    erw [← hc,mfderiv_comp 0 hq' ha.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv,ha.fderiv]
    rfl
  apply h.field_eq H (x := x)
  intro v
  have hh := hp (v,0)
  rw [function_plot_deriv hH hq'] at hh
  let A : M → F [⋀^Fin 2]→L[ℝ] ℝ := α
  let dH : M → F →L[ℝ] ℝ := mfderiv 𝓜 𝓡 H
  change A (q u) (D ∘ ![(v,0),(0,1)]) = dH (q u) (D (v,0)) at hh
  have he : D ∘ ![(v,0),(0,1)] = ![D (v,0),D (0,1)] := by
    funext i
    fin_cases i <;> rfl
  rw [he,Ds,Dt,hq₀] at hh
  exact hh

end Cutting.Degeneration.Transport

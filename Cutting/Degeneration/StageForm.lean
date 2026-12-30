module

public import Cutting.Degeneration.TangentSymplectic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Tactic.FinCases

/-!
# Transport of a tangent symplectic form

In inverse charts the pullback is computed on the composite plot.
This gives smoothness of its coefficients and commutation with the
exterior derivative. Invertibility of the tangent map enters only
when proving nondegeneracy.
-/

@[expose] public noncomputable section

open Filter Topology Set Manifold
open scoped ContDiff Manifold

namespace Cutting.Degeneration.Transport

variable {F M G N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace N] [ChartedSpace G N] {k : ℕ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable [IsManifold 𝓘(ℝ,G) ∞ N] {α : TangentForm G N k}

/-- A smooth coefficient field pulls back smoothly to any smooth plot. -/
theorem SmoothCoefficients.plot_smooth (h : SmoothCoefficients α)
    {f : F → N} {z : F} (hf : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ f z) :
    ContDiffAt ℝ ∞ (plotPull α f) z := by
  obtain ⟨hc,he⟩ := plotPull_local α hf
  have hl : ContDiff ℝ ∞ (ContinuousAlternatingMap.compContinuousLinearMapCLM :
      (F →L[ℝ] G) → (G [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (F [⋀^Fin k]→L[ℝ] ℝ)) := by
    rw [← contDiffOn_univ]
    exact (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  have hs : ContDiffAt ℝ ∞ (plotPull α (chartAt G (f z)).symm) (chartAt G (f z) (f z)) :=
    h (f z)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (chartAt G (f z) ∘ f)) z :=
    hc.fderiv_right (by simp)
  have hs' : ContDiffAt ℝ ∞
      (plotPull α (chartAt G (f z)).symm ∘ (chartAt G (f z) ∘ f)) z := hs.comp z hc
  exact ((hl.contDiffAt.comp z hd).clm_apply hs').congr_of_eventuallyEq he

variable [IsManifold 𝓘(ℝ,F) ∞ M] {f : M → N}

omit [IsManifold 𝓘(ℝ,G) ∞ N] in
theorem plotPull_tangentPull_chart (α : TangentForm G N k)
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ f) (x : M) :
    plotPull (tangentPull (F := F) α f) (chartAt F x).symm =ᶠ[𝓝 (chartAt F x x)]
      plotPull α (f ∘ (chartAt F x).symm) := by
  filter_upwards [(chartAt F x).open_target.eventually_mem
    ((chartAt F x).map_source (mem_chart_source F x))] with z hz
  have hd := mdifferentiableAt_atlas_symm (I := 𝓘(ℝ,F)) (chart_mem_atlas F x) hz
  unfold plotPull tangentPull
  rw [mfderiv_comp z ((hf _).mdifferentiableAt (by simp)) hd]
  rfl

theorem SmoothCoefficients.tangent_pull (h : SmoothCoefficients α)
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ f) :
    SmoothCoefficients (tangentPull (F := F) α f) := by
  intro x
  have hd : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F x).symm (chartAt F x x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas F x))
      ((chartAt F x).map_source (mem_chart_source F x))
  exact (h.plot_smooth ((hf _).comp _ hd)).congr_of_eventuallyEq
    (plotPull_tangentPull_chart α hf x)

theorem SmoothCoefficients.tangentExterior_pull (h : SmoothCoefficients α)
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ f) :
    tangentExterior (tangentPull (F := F) α f) =
      tangentPull (F := F) (tangentExterior α) f := by
  funext x
  have hd : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F x).symm (chartAt F x x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas F x))
      ((chartAt F x).map_source (mem_chart_source F x))
  exact (plotPull_tangentPull_chart α hf x).extDeriv_eq.trans
    ((h.exterior_pull ((hf _).comp _ hd)).symm.trans
      ((plotPull_tangentPull_chart (tangentExterior α) hf x).self_of_nhds.symm.trans
        (plotPull_center _ x)))

variable {Ω : TangentForm G N 2}

theorem TangentSymplectic.diffeomorph_pull (h : TangentSymplectic Ω)
    (j : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,G) M N ∞) :
    TangentSymplectic (tangentPull (F := F) Ω j) := by
  have hc := h.coefficients.tangent_pull j.contMDiff
  refine ⟨hc.section_smooth,hc,?_,?_⟩
  · rw [h.coefficients.tangentExterior_pull j.contMDiff,h.closed]
    rfl
  intro x u hu
  let D := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,G) j x
  have hb : Function.Bijective D := by
    obtain ⟨e,he⟩ := j.isInvertible_mfderiv (by simp) (x := x)
    change _ = D at he
    rw [← he]
    exact e.bijective
  apply hb.injective
  rw [map_zero]
  apply h.nondegenerate (j x)
  intro w
  obtain ⟨v,rfl⟩ := hb.surjective w
  have he : D ∘ ![u,v] = ![D u,D v] := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact hu v

end Cutting.Degeneration.Transport

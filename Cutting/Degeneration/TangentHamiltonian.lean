module

public import Cutting.Degeneration.TangentSymplectic
public import Cutting.Degeneration.SmoothDuality
public import Cutting.Degeneration.TangentField
import Mathlib.Tactic.FinCases

/-!
# Hamiltonian fields on the regular manifold

We use the convention ι_X Ω = -dH of the cut. Smoothness of the
field follows from local inversion of the contraction map.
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
set_option maxHeartbeats 700000

theorem pairing_swap {T : Type} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    (Ω : T [⋀^Fin 2]→L[ℝ] ℝ) (u v : T) : Ω ![u,v] = -Ω ![v,u] := by
  have he : ![v,u] ∘ Equiv.swap 0 1 = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg Ω he).symm.trans
    (Ω.toAlternatingMap.map_swap ![v,u] (show (0 : Fin 2) ≠ 1 by decide))

theorem function_plot_deriv {H : M → ℝ} {g : G → M} {z : G}
    (hH : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞ H)
    (hg : MDifferentiableAt 𝓘(ℝ,G) 𝓘(ℝ,F) g z) (v : G) :
    fderiv ℝ (H ∘ g) z v =
      mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) H (g z) (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,F) g z v) := by
  have hd := (hH (g z)).mdifferentiableAt (by simp)
  have h := mfderiv_comp z hd hg
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

namespace TangentSymplectic

variable [IsManifold 𝓘(ℝ,F) ∞ M] [FiniteDimensional ℝ F] {α : TangentForm F M 2}
  (h : TangentSymplectic α) (H : M → ℝ)

local notation "𝓜" => 𝓘(ℝ,F)
local notation "T" => TangentSpace 𝓜

/-- The negative sign puts the generator in the second slot of the
positive differential identity. -/
def field (x : M) : T x :=
  (tangent_vector_unique (α x) (h.nondegenerate x) (-mfderiv 𝓜 𝓘(ℝ,ℝ) H x)).choose

theorem field_first (x : M) (v : T x) :
    α x ![h.field H x,v] = -mfderiv 𝓜 𝓘(ℝ,ℝ) H x v :=
  (tangent_vector_unique (α x) (h.nondegenerate x) (-mfderiv 𝓜 𝓘(ℝ,ℝ) H x)).choose_spec.1 v

theorem field_second (x : M) (v : T x) :
    α x ![v,h.field H x] = mfderiv 𝓜 𝓘(ℝ,ℝ) H x v := by
  rw [pairing_swap,h.field_first]
  exact neg_neg (mfderiv 𝓜 𝓘(ℝ,ℝ) H x v : ℝ)

theorem field_eq {x : M} {u : T x}
    (hu : ∀ v : T x, α x ![v,u] = mfderiv 𝓜 𝓘(ℝ,ℝ) H x v) :
    u = h.field H x := by
  apply (tangent_vector_unique (α x) (h.nondegenerate x) (-mfderiv 𝓜 𝓘(ℝ,ℝ) H x)).choose_spec.2
  intro v
  rw [pairing_swap,hu]
  rfl

theorem field_smooth (hH : ContMDiff 𝓜 𝓘(ℝ,ℝ) ∞ H) :
    ContMDiff 𝓜 ((𝓜).prod 𝓜) ∞ (fun x => Bundle.TotalSpace.mk' F x (h.field H x)) := by
  apply smooth_field_of_chart
  intro x
  let e := chartAt F x
  have he : e ∈ atlas F M := chart_mem_atlas F x
  have hx : e x ∈ e.target := e.map_source (mem_chart_source F _)
  have hd : ContMDiffAt 𝓜 𝓜 ∞ e.symm (e x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hx
  have hs : ContDiffAt ℝ ∞ (H ∘ e.symm) (e x) :=
    contMDiffAt_iff_contDiffAt.mp ((hH _).comp _ hd)
  have ha : ContDiffAt ℝ ∞ (fun y => -fderiv ℝ (H ∘ e.symm) y) (e x) :=
    (hs.fderiv_right (by simp)).neg
  refine smooth_pairing_inverse (h.coefficients x) ha ?_ ?_
  · rw [plotPull_center]
    exact h.nondegenerate x
  filter_upwards [e.open_target.eventually_mem hx] with z hz
  intro v
  have hd' := mdifferentiableAt_atlas_symm (I := 𝓜) he hz
  change _ = -(fderiv ℝ (H ∘ e.symm) z v)
  rw [function_plot_deriv hH hd']
  let D := mfderiv 𝓜 𝓜 e.symm z
  let u : F := fieldInChart (h.field H) e z
  have heq : D ∘ ![u,v] = ![h.field H (e.symm z),D v] := by
    funext i
    fin_cases i
    · exact fieldInChart_inverse (h.field H) he hz
    rfl
  exact (congrArg (α (e.symm z)) heq).trans (h.field_first _ _ _)

/-- The symplectic pairing of the two Hamiltonian fields. -/
def bracket (K : M → ℝ) (x : M) : ℝ := α x ![h.field H x,h.field K x]

theorem bracket_deriv (K : M → ℝ) (x : M) :
    h.bracket H K x = mfderiv 𝓜 𝓘(ℝ,ℝ) K x (h.field H x) :=
  h.field_second K x _

end TangentSymplectic

end Cutting.Degeneration.Transport

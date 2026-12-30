module

public import Cutting.Degeneration.OrbitTangent

/-!
# Regular inverse-chart representatives

Extend a local lift by a constant representative outside a
neighbourhood. This lets us apply the rotations to every value of the
lift while keeping its germ unchanged.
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

theorem OrbitAtlas.regular_lift (J : OrbitAtlas (cutMk K) (regularCut L A d t K) F)
    (x : regularCut L A d t K) :
    letI := J.charts
    let e := chartAt F x
    ∃ p : F → cutLocus L A d t, (∀ z, RegularLevel (balance (p z).val) d) ∧
      ContDiffAt ℝ ∞ (fun z => (p z).val) (e x) ∧
      ∀ᶠ z in 𝓝 (e x), cutMk K (p z) = (e.symm z).val := by
  classical
  let _ := J.charts
  intro e
  obtain ⟨q,hq,he⟩ := (J.chart _ (chart_mem_atlas F x)).lift _ (e.map_source (mem_chart_source F _))
  have hr : ∀ᶠ z in 𝓝 (e x), RegularLevel (balance (q z).val) d := by
    filter_upwards [he] with z hz
    exact (cutMk_mem_regularCut K _).mp (hz.symm ▸ (e.symm z).property)
  let p (z : F) := if RegularLevel (balance (q z).val) d then q z else q (e x)
  have hp : p =ᶠ[𝓝 (e x)] q := hr.mono fun _ hz => ite_eq_left hz
  refine ⟨p,?_,hq.congr_of_eventuallyEq (hp.mono fun _ h => congrArg Subtype.val h),?_⟩
  · intro z
    unfold p
    split
    · assumption
    exact hr.self_of_nhds
  filter_upwards [hp,he] with z hz hz'
  rw [hz,hz']

end Cutting.Degeneration.Transport

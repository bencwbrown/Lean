module

public import Cutting.Degeneration.OrbitChartForm
public import Cutting.Degeneration.OrbitAtlasMaps
public import Cutting.Degeneration.ChartRank
import Mathlib.Tactic.FinCases

/-!
# Symplectic forms in the quotient atlas

Test each inverse chart along a plot that realises every tangent
vector on the compact level. The rank of the restricted ambient
pairing forces the chart pairing to be nondegenerate.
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

variable [Fintype σ] {Q F : Type} [TopologicalSpace Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {π : cutLocus L (affineBalances U lam) d t → Q} {Z : Set Q}
  {e : OpenPartialHomeomorph Z F}

open scoped Manifold
open Manifold

theorem comp_form_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : F [⋀^Fin 2]→L[ℝ] ℝ) (D : Y →L[ℝ] F) (u v : Y) :
    Ω.compContinuousLinearMap D ![u,v] = Ω ![D u,D v] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The chart data for the reduced two-form. This assertion refers
to every chart in the atlas on the original quotient topology. -/
structure SymplecticAtlas {A : Set (ι → ℝ)} {π : cutLocus L A d t → Q}
    (H : OrbitAtlas π Z F) : Prop where
  closed : letI := H.charts
    ∀ e ∈ atlas F Z, ∀ z ∈ e.target,
      ContDiffAt ℝ ∞ (orbitForm π e) z ∧ extDeriv (orbitForm π e) z = 0
  compatible : letI := H.charts
    ∀ e ∈ atlas F Z, ∀ b ∈ atlas F Z, ∀ z ∈ e.target, e.symm z ∈ b.source →
      (orbitForm π b (b (e.symm z))).compContinuousLinearMap (fderiv ℝ (b ∘ e.symm) z) =
        orbitForm π e z
  nondegenerate : letI := H.charts
    ∀ e ∈ atlas F Z, ∀ z ∈ e.target, ∀ u : F,
      (∀ v : F, orbitForm π e z ![u,v] = 0) → u = 0

variable [DecidableEq σ] [FiniteDimensional ℝ F]

theorem symplectic_atlas (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L)
    (hf : Module.finrank ℝ F = 2 * (Fintype.card σ + Fintype.card κ + 1))
    (hc : Continuous π) (ho : IsOpen Z)
    (hπ : ∀ a b, π a = π b → cutMk (phaseMap W).ker a = cutMk (phaseMap W).ker b)
    (hr : ∀ p, π p ∈ Z → RegularLevel (balance p.val) d)
    (H : OrbitAtlas π Z F) : SymplecticAtlas H := by
  let _ := H.charts
  refine ⟨fun e he _ hz => (H.chart e he).form_closed hw hπ hr hz,
    fun e he b hb _ hz hs => (H.chart e he).form_transition hw hπ hr (H.chart b hb) hz hs,?_⟩
  intro e he z hz
  have hh := H.chart e he
  obtain ⟨q,_,hq⟩ := hh.lift z hz
  let a := q z
  have ha : π a = (e.symm z).val := hq.self_of_nhds
  have hreg := hr a (ha.symm ▸ (e.symm z).property)
  obtain ⟨p,hp,hs,hd⟩ := graphPlane_plot hL a hreg
  obtain ⟨c,hc₀,hc',heq⟩ := hh.coordinates hc ho p 0 hs z hz (by rwa [hp])
  have h := hh.form_pullback hw hπ hr p hs c hc' (by rwa [hc₀]) heq
  rw [hc₀] at h
  apply chart_nondegenerate hw B hsplit hL a hreg hf (fderiv ℝ c 0)
  intro u v
  rw [← comp_form_apply,h,liftForm_apply,hd,hd]

end Cutting.Degeneration.Transport

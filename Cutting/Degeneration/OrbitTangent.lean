module

public import Cutting.Degeneration.TangentSymplectic
public import Cutting.Degeneration.ChartTransport

/-!
# The reduced symplectic form on the tangent bundle

The chart forms of the cut determine one section. We recover
the original reduction formula on all locally lifted plots and
show uniqueness even among arbitrary fields of alternating forms.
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

section Forms

variable {π : cutLocus L A d t → Q} {J : OrbitAtlas π Z F}

def OrbitAtlas.reducedForm (J : OrbitAtlas π Z F) :
    letI := J.charts
    TangentForm F Z 2 := by
  let _ := J.charts
  exact tangentAssemble (orbitForm π)

theorem SymplecticAtlas.coefficients (h : SymplecticAtlas J) :
    letI := J.charts
    ChartCoefficients J.reducedForm (orbitForm π) := by
  let _ := J.charts
  let _ : IsManifold 𝓘(ℝ,F) ∞ Z := J.manifold
  exact tangent_glue h.compatible

theorem SymplecticAtlas.intrinsic (h : SymplecticAtlas J) :
    letI := J.charts
    letI : IsManifold 𝓘(ℝ,F) ∞ Z := J.manifold
    TangentSymplectic J.reducedForm := by
  let _ := J.charts
  let _ : IsManifold 𝓘(ℝ,F) ∞ Z := J.manifold
  exact tangent_symplectic_of_charts h.coefficients h.closed h.nondegenerate

theorem SymplecticAtlas.unique (h : SymplecticAtlas J) :
    letI := J.charts
    ∃! α : TangentForm F Z 2, ChartCoefficients α (orbitForm π) := by
  let _ := J.charts
  let _ : IsManifold 𝓘(ℝ,F) ∞ Z := J.manifold
  exact ⟨J.reducedForm,h.coefficients,fun _ ha => ha.unique⟩

/-- Pullback along a plot agrees with the ambient form evaluated
on any smooth moment-level lift. -/
def OrbitAtlas.Reduces (J : OrbitAtlas π Z F) :
    letI := J.charts
    TangentForm F Z 2 → Prop := by
  let _ := J.charts
  exact fun α => ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → Z)
    (x : V) (p : V → cutLocus L A d t), ContDiffAt ℝ ∞ (fun y => (p y).val) x →
      (∀ᶠ y in 𝓝 x, π (p y) = (f y).val) → plotPull α f x = liftForm p x

theorem OrbitAtlas.unique_reduction (J : OrbitAtlas π Z F) (h : J.Reduces J.reducedForm) :
    letI := J.charts
    ∃! α : TangentForm F Z 2, J.Reduces α := by
  let _ := J.charts
  let _ : IsManifold 𝓘(ℝ,F) ∞ Z := J.manifold
  refine ⟨J.reducedForm,h,fun α ha => tangentForm_ext fun x => ?_⟩
  obtain ⟨p,hp,he⟩ := (J.chart _ (chart_mem_atlas F x)).lift _
    ((chartAt F x).map_source (mem_chart_source F x))
  exact (ha _ _ p hp he).trans (h _ _ p hp he).symm

end Forms

variable [Fintype σ] {π : cutLocus L (affineBalances U lam) d t → Q}
  {J : OrbitAtlas π Z F}

theorem OrbitAtlas.reduces (J : OrbitAtlas π Z F)
    (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (hπ : ∀ a b, π a = π b → cutMk (phaseMap W).ker a = cutMk (phaseMap W).ker b)
    (hr : ∀ p, π p ∈ Z → RegularLevel (balance p.val) d) :
    J.Reduces J.reducedForm := by
  let _ := J.charts
  intro V _ _ f x p hp he
  let e := chartAt F (f x)
  have hx : f x ∈ e.source := mem_chart_source F _
  have hh := J.chart e (chart_mem_atlas F _)
  have hl : HasOrbitLift π f x := ⟨p,hp,he⟩
  have hd := (J.smooth_iff f x).mpr hl
  have heq : ∀ᶠ y in 𝓝 x, π (p y) = (e.symm ((e ∘ f) y)).val := by
    filter_upwards [he,hd.continuousAt.eventually (e.open_source.eventually_mem hx)] with y hy hy'
    rw [Function.comp_apply,e.left_inv hy']
    exact hy
  unfold plotPull
  rw [plot_coordinates (hd.mdifferentiableAt (by simp))]
  exact hh.form_pullback hw hπ hr p hp (e ∘ f) (hh.read f x hx hl) (e.map_source hx) heq

variable {Q₁ : Type} [TopologicalSpace Q₁] {Z₁ : Set Q₁}
  {s : ℝ} {π₁ : cutLocus L (affineBalances U lam) d s → Q₁}
  {J₁ : OrbitAtlas π₁ Z₁ F} {g : Z₁ → Z}

omit [Fintype σ] in
theorem ChartPullback.tangent (h : ChartPullback J₁ J g) :
    letI := J₁.charts
    letI := J.charts
    MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,F) g →
      tangentPull J.reducedForm g = J₁.reducedForm := by
  let _ := J₁.charts
  let _ := J.charts
  intro hg
  exact tangent_pull_of_charts (Ω := orbitForm π₁) (Ψ := orbitForm π) hg
    (fun e he b hb z hz hs => (h e he b hb z hz hs).2)

end Cutting.Degeneration.Transport

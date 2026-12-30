module

public import Cutting.Degeneration.OrbitSymplectic

/-!
# Pullbacks under maps of quotient manifolds

A form identity tested on lifted plots can be read as the usual
Jacobian identity in every pair of overlapping source and target
charts. Only the target needs to be a quotient by the cut action.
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

variable {Q₁ : Type} [TopologicalSpace Q₁] {Z₁ : Set Q₁}
  {s : ℝ} {π₁ : cutLocus L (affineBalances U lam) d s → Q₁}

def ChartPullback (J : OrbitAtlas π₁ Z₁ F) (J' : OrbitAtlas π Z F)
    (g : Z₁ → Z) : Prop :=
  letI := J.charts
  letI := J'.charts
  ∀ e ∈ atlas F Z₁, ∀ b ∈ atlas F Z, ∀ z ∈ e.target, g (e.symm z) ∈ b.source →
    ContDiffAt ℝ ∞ (b ∘ g ∘ e.symm) z ∧
    (orbitForm π b (b (g (e.symm z)))).compContinuousLinearMap
      (fderiv ℝ (b ∘ g ∘ e.symm) z) = orbitForm π₁ e z

theorem chart_pullback (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (hπ : ∀ a b, π a = π b → cutMk (phaseMap W).ker a = cutMk (phaseMap W).ker b)
    (hr : ∀ p, π p ∈ Z → RegularLevel (balance p.val) d)
    (J : OrbitAtlas π₁ Z₁ F) (J' : OrbitAtlas π Z F)
    (g : Z₁ → Z) (hg : Continuous g)
    (hh : ∀ (f : F → Z₁) (x : F), HasOrbitLift π₁ f x →
      HasOrbitLift π (g ∘ f) x ∧
      quotientForm π (Subtype.val ∘ g ∘ f) x = quotientForm π₁ (Subtype.val ∘ f) x) :
    ChartPullback J J' g := by
  let _ := J.charts
  let _ := J'.charts
  intro e he b hb z hz hs
  have h := J'.chart b hb
  obtain ⟨hl,heq⟩ := hh e.symm z ((J.chart e he).lift z hz)
  have hd := h.read _ z hs hl
  obtain ⟨p,hp,hm⟩ := hl
  have ht := hr (p z) (by rw [hm.self_of_nhds]; exact (g (e.symm z)).property)
  refine ⟨hd,?_⟩
  have hv := quotientForm_eq hw hπ (f := Subtype.val ∘ g ∘ e.symm) ht
    (hp.differentiableAt (by simp)) hm
  refine (h.form_pullback hw hπ hr p hp (b ∘ g ∘ e.symm) hd (b.map_source hs) ?_).trans
    (hv.symm.trans heq)
  have hc : ContinuousAt (g ∘ e.symm) z := hg.continuousAt.comp (e.continuousAt_symm hz)
  filter_upwards [hm,hc.eventually (b.open_source.eventually_mem hs)] with y hy hy'
  rw [Function.comp_apply,b.left_inv hy']
  exact hy

end Cutting.Degeneration.Transport

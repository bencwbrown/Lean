module

public import Cutting.Degeneration.OrbitAtlas
public import Cutting.Degeneration.FormComposition

/-!
# The reduced form on open chart domains

The form in a chart is the pullback along its inverse. Every smooth
lift to the moment level calculates that expression, even after an
arbitrary smooth change of parameters. In particular the chart
expressions agree on overlaps.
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

def orbitForm {A : Set (ι → ℝ)} (π : cutLocus L A d t → Q)
    (e : OpenPartialHomeomorph Z F) :=
  quotientForm π (Subtype.val ∘ e.symm)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace OrbitChart

omit [Fintype σ] in
theorem coordinates (he : OrbitChart π e) (hc : Continuous π) (ho : IsOpen Z)
    (p : V → cutLocus L (affineBalances U lam) d t) (x : V)
    (hp : ContDiffAt ℝ ∞ (fun y => (p y).val) x)
    (z : F) (hz : z ∈ e.target) (hx : π (p x) = (e.symm z).val) :
    ∃ c : V → F, c x = z ∧ ContDiffAt ℝ ∞ c x ∧
      ∀ᶠ y in 𝓝 x, π (p y) = (e.symm (c y)).val := by
  classical
  have hm : ContinuousAt p x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hp.continuousAt
  let f := fun y => if h : π (p y) ∈ Z then (⟨π (p y),h⟩ : Z) else e.symm z
  have hn : π (p x) ∈ Z := hx.symm ▸ (e.symm z).property
  have hf : ∀ᶠ y in 𝓝 x, π (p y) = (f y).val :=
    ((hc.continuousAt.comp hm).eventually (ho.eventually_mem hn)).mono
      fun y hy => by simp only [f,dite_eq_left (show π (p y) ∈ Z from hy)]
  have hfx : f x = e.symm z := Subtype.ext (hf.self_of_nhds.symm.trans hx)
  have hs : f x ∈ e.source := by rw [hfx]; exact e.map_target hz
  have hl : HasOrbitLift π f x := ⟨p,hp,hf⟩
  refine ⟨e ∘ f,by rw [Function.comp_apply,hfx,e.right_inv hz],he.read f x hs hl,?_⟩
  filter_upwards [hf,(hl.continuousAt hc).eventually (e.open_source.eventually_mem hs)]
    with y hy hy'
  rw [Function.comp_apply,e.left_inv hy']
  exact hy

variable (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
  (hπ : ∀ a b, π a = π b → cutMk (phaseMap W).ker a = cutMk (phaseMap W).ker b)
  (hr : ∀ p, π p ∈ Z → RegularLevel (balance p.val) d)

include hw hπ hr

theorem form_closed (he : OrbitChart π e) {z : F} (hz : z ∈ e.target) :
    ContDiffAt ℝ ∞ (orbitForm π e) z ∧ extDeriv (orbitForm π e) z = 0 := by
  obtain ⟨p,hp,heq⟩ := he.lift z hz
  exact quotientForm_closed hw hπ (hr (p z) (by rw [heq.self_of_nhds]; exact (e.symm z).property))
    hp heq

theorem form_pullback (he : OrbitChart π e) {x : V}
    (p : V → cutLocus L (affineBalances U lam) d t)
    (hp : ContDiffAt ℝ ∞ (fun y => (p y).val) x)
    (c : V → F) (hd : ContDiffAt ℝ ∞ c x) (hz : c x ∈ e.target)
    (heq : ∀ᶠ y in 𝓝 x, π (p y) = (e.symm (c y)).val) :
    (orbitForm π e (c x)).compContinuousLinearMap (fderiv ℝ c x) = liftForm p x := by
  obtain ⟨q,hq,ha⟩ := he.lift (c x) hz
  have hb := hr (q (c x)) (by rw [ha.self_of_nhds]; exact (e.symm (c x)).property)
  have hb' := hr (p x) (by rw [heq.self_of_nhds]; exact (e.symm (c x)).property)
  let f := Subtype.val ∘ e.symm
  have hh : ∀ᶠ y in 𝓝 x, π (p y) = (f ∘ c) y := heq
  exact (quotientForm_comp hw hπ (f := f) hb (hq.differentiableAt (by simp)) ha
    (hd.differentiableAt (by simp)) rfl).symm.trans
    (quotientForm_eq hw hπ hb' (hp.differentiableAt (by simp)) hh)

theorem form_transition (he : OrbitChart π e) {b : OpenPartialHomeomorph Z F}
    (hb : OrbitChart π b) {z : F} (hz : z ∈ e.target) (hs : e.symm z ∈ b.source) :
    (orbitForm π b (b (e.symm z))).compContinuousLinearMap (fderiv ℝ (b ∘ e.symm) z) =
      orbitForm π e z := by
  have hl := he.lift z hz
  have hd := hb.read e.symm z hs hl
  obtain ⟨p,hp,hm⟩ := hl
  have hr' := hr (p z) (by rw [hm.self_of_nhds]; exact (e.symm z).property)
  refine (hb.form_pullback hw hπ hr (x := z) p hp (b ∘ e.symm) hd (b.map_source hs) ?_).trans
    (quotientForm_eq hw hπ (f := Subtype.val ∘ e.symm) hr' (hp.differentiableAt (by simp)) hm).symm
  filter_upwards [hm,(e.continuousAt_symm hz).eventually (b.open_source.eventually_mem hs)]
    with y hy hy'
  rw [Function.comp_apply,b.left_inv hy']
  exact hy

end OrbitChart

end Cutting.Degeneration.Transport

module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# A quotient atlas from local lifts

If each chart reads smooth coordinates on lifted plots and has
local smooth lifts of its inverse, these two facts compose to give
smooth transition functions. In the resulting manifold, the same
lifting criterion detects smoothness of every plot.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff Manifold
namespace Cutting.Degeneration.Transport

variable {E Q F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Q] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set E} {A : Set Q} {π : S → Q}

/-- A lift to the original level, smooth as an ambient-valued map. -/
def HasOrbitLift (π : S → Q) {A : Set Q}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → A) (x : V) : Prop :=
  ∃ p : V → S, ContDiffAt ℝ ∞ (fun y => (p y).val) x ∧
    ∀ᶠ y in 𝓝 x, π (p y) = (f y).val

/-- A quotient chart can be tested in both directions by lifts. -/
structure OrbitChart (π : S → Q) {A : Set Q} (e : OpenPartialHomeomorph A F) : Prop where
  read : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → A) (x : V),
    f x ∈ e.source → HasOrbitLift π f x → ContDiffAt ℝ ∞ (e ∘ f) x
  lift : ∀ x ∈ e.target, HasOrbitLift π e.symm x

/-- A smooth manifold structure on the specified part of the orbit
space, characterised by local lifts for its plots. -/
structure OrbitAtlas (π : S → Q) (A : Set Q) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  charts : ChartedSpace F A
  manifold : letI := charts
    IsManifold 𝓘(ℝ, F) ∞ A
  smooth_iff : letI := charts
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → A) (x : V),
      ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ f x ↔ HasOrbitLift π f x

section Lift

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}

theorem HasOrbitLift.continuousAt {f : V → A} (h : HasOrbitLift π f x)
    (hπ : Continuous π) : ContinuousAt f x := by
  obtain ⟨p,hp,he⟩ := h
  have ha : ContinuousAt p x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hp.continuousAt
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    ((hπ.continuousAt.comp ha).congr he)

omit [TopologicalSpace Q] in
theorem HasOrbitLift.comp {f : F → A} {g : V → F} (h : HasOrbitLift π f (g x))
    (hg : ContDiffAt ℝ ∞ g x) : HasOrbitLift π (f ∘ g) x := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p ∘ g,hp.comp x hg,hg.continuousAt.eventually he⟩

omit [TopologicalSpace Q] in
theorem HasOrbitLift.congr {f g : V → A} (h : HasOrbitLift π f x) (he : f =ᶠ[𝓝 x] g) :
    HasOrbitLift π g x := by
  obtain ⟨p,hp,ha⟩ := h
  refine ⟨p,hp,?_⟩
  filter_upwards [ha,he] with y hy he'
  exact hy.trans (congrArg Subtype.val he')

end Lift

theorem OrbitChart.change {e : OpenPartialHomeomorph A F} (h : OrbitChart π e)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (i : F ≃L[ℝ] G) :
    OrbitChart π (e.transHomeomorph i.toHomeomorph) := by
  constructor
  · intro V _ _ f x hx hf
    exact i.contDiff.contDiffAt.comp x (h.read f x hx hf)
  intro z hz
  exact (h.lift (i.symm z) hz).comp (g := i.symm) i.symm.contDiff.contDiffAt

theorem orbit_atlas (π : S → Q) (hπ : Continuous π) (A : Set Q) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hc : ∀ x : A, ∃ e : OpenPartialHomeomorph A F, x ∈ e.source ∧ OrbitChart π e) :
    Nonempty (OrbitAtlas π A F) := by
  choose e he h using hc
  let cs : ChartedSpace F A :=
    { atlas := Set.range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := fun x => Set.mem_range_self x }
  have hm : IsManifold 𝓘(ℝ, F) ∞ A := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ z hz
    have h₁ : z ∈ (e x).target := hz.1.1
    have h₂ : (e x).symm z ∈ (e y).source := hz.1.2
    change ContDiffWithinAt ℝ ∞ ((e y) ∘ (e x).symm) _ z
    exact ((h y).read _ z h₂ ((h x).lift z h₁)).contDiffWithinAt
  refine ⟨cs,hm,?_⟩
  intro V _ _ f x
  let a := e (f x)
  have ha : f x ∈ a.source := he (f x)
  rw [contMDiffAt_iff_target]
  change ContinuousAt f x ∧ ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,F) ∞ (a ∘ f) x ↔ _
  constructor
  · rintro ⟨h₁,h₂⟩
    have hl := (h (f x)).lift ((a ∘ f) x) (a.map_source ha)
    refine (hl.comp (g := a ∘ f) (contMDiffAt_iff_contDiffAt.mp h₂)).congr ?_
    filter_upwards [h₁.eventually (a.open_source.eventually_mem ha)] with y hy
    exact a.left_inv hy
  intro hl
  exact ⟨hl.continuousAt hπ,((h (f x)).read f x ha hl).contMDiffAt⟩

end Cutting.Degeneration.Transport

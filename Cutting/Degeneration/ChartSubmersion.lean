module

public import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import all Mathlib.Geometry.Manifold.Submersion

/-!
# Projection in a single chart

A global chart can have a proper open target. Its first coordinate still
gives a submersion, with no condition on the other coordinates. This lets
the same chart cover every point of the regular family upstairs.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open Manifold
namespace Cutting.Degeneration.Transport

/-- If two ambient formulas restrict to mutually inverse maps from S
to an open set D and back, they give a global chart of S. -/
theorem chartFromAmbient {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {D : Set Y} (ho : IsOpen D) (f : X → Y) (g : Y → X)
    (hf : Continuous f) (hg : ContinuousOn g D)
    (hm : Set.MapsTo f S D) (hn : Set.MapsTo g D S)
    (hl : Set.LeftInvOn g f S) (hr : Set.RightInvOn g f D) (hne : S.Nonempty) :
    ∃ e : OpenPartialHomeomorph S Y, e.source = Set.univ ∧ e.target = D ∧
      (∀ x, e x = f x.val) ∧ ∀ y ∈ D, (e.symm y).val = g y := by
  classical
  let G : Y → S := fun y => if h : y ∈ D then ⟨g y, hn h⟩ else ⟨hne.choose, hne.choose_spec⟩
  have hG (y) (hy : y ∈ D) : (G y).val = g y := by simp [G, hy]
  have hcont : ContinuousOn G D :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hg.congr hG)
  let e : OpenPartialHomeomorph S Y :=
    { toFun := fun x => f x.val
      invFun := G
      source := Set.univ
      target := D
      map_source' := fun x _ => hm x.property
      map_target' := fun _ _ => Set.mem_univ _
      left_inv' := fun x _ => Subtype.ext ((hG _ (hm x.property)).trans (hl x.property))
      right_inv' := fun y hy => (congrArg f (hG y hy)).trans (hr hy)
      open_source := isOpen_univ
      open_target := ho
      continuousOn_toFun := (hf.comp continuous_subtypeVal).continuousOn
      continuousOn_invFun := hcont }
  exact ⟨e, rfl, rfl, fun _ => rfl, hG⟩

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {E F X : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X]

/-- The submersion has the normal form of a projection in the given
chart. The topology on X is the one with which we started. -/
theorem chartSubmersion (e : OpenPartialHomeomorph X (E × F)) (he : e.source = Set.univ)
    (π : X → E) (hπ : ∀ x, (e x).1 = π x) :
    ∃ cs : ChartedSpace (E × F) X, letI := cs
      IsManifold 𝓘(𝕜, E × F) ∞ X ∧
      IsSubmersion 𝓘(𝕜, E × F) 𝓘(𝕜, E) ∞ π ∧
      e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E × F) ∞ X := by
  let cs := e.singletonChartedSpace he
  have hm : IsManifold 𝓘(𝕜, E × F) ∞ X := e.isManifold_singleton he
  have ha : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E × F) ∞ X :=
    IsManifold.subset_maximalAtlas (Set.mem_singleton e)
  refine ⟨cs, hm, ?_, ha⟩
  apply IsSubmersionOfComplement.isSubmersion (F := F)
  intro x
  refine IsSubmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.refl 𝕜 (E × F))
    e (OpenPartialHomeomorph.refl E) (by rw [he]; exact Set.mem_univ x)
    (Set.mem_univ _) ha (IsManifold.subset_maximalAtlas (Set.mem_singleton _))
    (fun _ _ => Set.mem_univ _) ?_
  intro z hz
  change π (e.symm z) = z.1
  rw [← hπ, e.right_inv (by simpa using hz)]

end Cutting.Degeneration.Transport

/-! ## Smoothness of the embedding in ambient coordinates -/

open scoped ContDiff Manifold
namespace Cutting.Degeneration.Transport

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A Y : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {S : Set A} [ChartedSpace Y S] {e : OpenPartialHomeomorph S Y}
  (he : e.source = Set.univ) (ha : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, Y) ∞ S)
  {g : Y → A} (hg : ContDiffOn 𝕜 ∞ g e.target)
  (hge : ∀ y ∈ e.target, (e.symm y).val = g y)

include he ha hg hge

/-- Smoothness of the ambient parametrisation gives a smooth inclusion. -/
theorem chartSmoothInclusion :
    ContMDiff 𝓘(𝕜, Y) 𝓘(𝕜, A) ∞ (Subtype.val : S → A) := by
  have hs (x : S) : x ∈ e.source := he.symm ▸ Set.mem_univ x
  have h : (Subtype.val : S → A) = g ∘ e := by
    funext x
    rw [Function.comp_apply, ← hge _ (e.map_source (hs x)), e.left_inv (hs x)]
  rw [h]
  intro x
  have h₁ := contMDiffAt_of_mem_maximalAtlas ha (hs x)
  have h₂ := hg.contDiffAt (e.open_target.mem_nhds (e.map_source (hs x)))
  exact h₂.contMDiffAt.comp x h₁

/-- A parametrisation is smooth exactly when its ambient coordinates
are smooth. Thus the chart captures the induced smooth structure. -/
theorem chartSmooth_iff {f : A → Y} (hf : ContDiff 𝕜 ∞ f) (hfe : ∀ x, e x = f x.val)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B] (p : B → S) (b : B) :
    ContMDiffAt 𝓘(𝕜, B) 𝓘(𝕜, Y) ∞ p b ↔ ContDiffAt 𝕜 ∞ (fun x => (p x).val) b := by
  constructor
  · intro hp
    exact ((chartSmoothInclusion he ha hg hge (p b)).comp b hp).contDiffAt
  · intro hp
    have hs (x : S) : x ∈ e.source := he.symm ▸ Set.mem_univ x
    have h : e ∘ p = f ∘ (fun x => (p x).val) := funext fun x => hfe (p x)
    have hex : ContMDiffAt 𝓘(𝕜, B) 𝓘(𝕜, Y) ∞ (e ∘ p) b := by
      rw [h]
      exact (hf.contDiffAt.comp b hp).contMDiffAt
    have hback := contMDiffAt_symm_of_mem_maximalAtlas ha (e.map_source (hs (p b)))
    have hcomp := hback.comp b hex
    rw [show e.symm ∘ (e ∘ p) = p from funext fun x => e.left_inv (hs (p x))] at hcomp
    exact hcomp

end Cutting.Degeneration.Transport

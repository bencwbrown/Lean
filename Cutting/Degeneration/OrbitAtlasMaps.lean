module

public import Cutting.Degeneration.OrbitAtlas

/-!
# Maps between quotient atlases

Testing on plots from the chart model suffices. Apply the criterion
to an inverse chart to recover the manifold derivative. In particular
a change of choices in the construction of an atlas induces the
identity diffeomorphism on the underlying space.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff Manifold
namespace Cutting.Degeneration.Transport.OrbitAtlas

variable {E E' Q Q' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace Q] [TopologicalSpace Q']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set E} {A : Set Q} {π : S → Q}
  {S' : Set E'} {A' : Set Q'} {π' : S' → Q'}

/-- Every chart of an atlas specified by the lifting criterion
has the corresponding forward and inverse lifting properties. -/
theorem chart (H : OrbitAtlas π A F) :
    letI := H.charts
    ∀ e ∈ atlas F A, OrbitChart π e := by
  let _ := H.charts
  let _ : IsManifold 𝓘(ℝ,F) ∞ A := H.manifold
  intro e he
  have h : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,F) ∞ A := IsManifold.subset_maximalAtlas he
  constructor
  · intro V _ _ f x hx hf
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas h hx).comp x ((H.smooth_iff f x).mpr hf))
  intro z hz
  exact (H.smooth_iff e.symm z).mp (contMDiffAt_symm_of_mem_maximalAtlas h hz)

theorem contMDiff_iff (H : OrbitAtlas π A F) (H' : OrbitAtlas π' A' F)
    (g : A → A') :
    letI := H.charts
    letI := H'.charts
    ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ g ↔
      ∀ (f : F → A) (x : F), HasOrbitLift π f x → HasOrbitLift π' (g ∘ f) x := by
  let _ := H.charts
  let _ := H'.charts
  constructor
  · intro hg f x h
    exact (H'.smooth_iff _ x).mp ((hg (f x)).comp x ((H.smooth_iff _ _).mpr h))
  intro h x
  let a := extChartAt 𝓘(ℝ,F) x
  have ha : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ a.symm (a x) := by
    have hh := contMDiffWithinAt_extChartAt_symm_range_self (I := 𝓘(ℝ,F)) (n := ∞) x
    exact hh.contMDiffAt (by simp)
  have hl := h a.symm (a x) ((H.smooth_iff _ _).mp ha)
  exact contMDiffAt_iff_source.mpr ((H'.smooth_iff _ _).mpr hl).contMDiffWithinAt

/-- Equivalence of the local lifting tests makes the given
homeomorphism a diffeomorphism in the two quotient atlases. -/
theorem diffeomorph (H : OrbitAtlas π A F) (H' : OrbitAtlas π' A' F)
    (e : A ≃ₜ A')
    (h : ∀ (f : F → A) (x : F), HasOrbitLift π f x ↔ HasOrbitLift π' (e ∘ f) x) :
    letI := H.charts
    letI := H'.charts
    ∃ j : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) A A' ∞, ∀ x, j x = e x := by
  let _ := H.charts
  let _ := H'.charts
  refine ⟨⟨e.toEquiv,(H.contMDiff_iff H' e).mpr (fun f x => (h f x).mp),
    (H'.contMDiff_iff H e.symm).mpr ?_⟩,fun _ => rfl⟩
  intro f x hf
  apply (h (e.symm ∘ f) x).mpr
  have he : e ∘ e.symm ∘ f = f := funext fun y => e.apply_symm_apply (f y)
  rwa [he]

/-- Keep both charted space arguments explicit even when the
underlying topological spaces coincide. -/
def Identifies (H : OrbitAtlas π A F) (H' : OrbitAtlas π' A' F) (e : A ≃ₜ A') : Prop :=
  letI := H.charts
  letI := H'.charts
  ∃ j : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) A A' ∞, ∀ x, j x = e x

theorem independent (H H' : OrbitAtlas π A F) :
    H.Identifies H' (Homeomorph.refl A) :=
  H.diffeomorph H' _ (fun _ _ => Iff.rfl)

end Cutting.Degeneration.Transport.OrbitAtlas

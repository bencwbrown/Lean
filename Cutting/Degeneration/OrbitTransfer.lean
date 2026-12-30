module

public import Cutting.Degeneration.OrbitAtlas
public import Cutting.Degeneration.HopfTransport

/-!
# Moving the atlas along a quotient comparison

The new projection and the original one agree after the change of
target. Smoothness is therefore still equivalent to a smooth local
lift to the same level, and the comparison is a diffeomorphism.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E Q F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set E} {π : S → Q} {A : Set Q} {a : S}

open scoped Manifold
open Cutting.Degeneration.Hopf

variable {Q' : Type} [TopologicalSpace Q'] {π' : S → Q'} {A' : Set Q'}

/-- This construction keeps the given topology on both targets. -/
theorem OrbitAtlas.transfer (H : OrbitAtlas π A F) (e : Q ≃ₜ Q')
    (he : ∀ p, e (π p) = π' p) (ha : ∀ q, q ∈ A ↔ e q ∈ A') :
    ∃ H' : OrbitAtlas π' A' F, letI := H.charts; letI := H'.charts
      ∃ j : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) A A' ∞, ∀ x, (j x).val = e x.val := by
  let _ := H.charts
  let _ := H.manifold
  let i : A ≃ₜ A' := e.subtype ha
  let _ := transportAtlas F i.symm
  let j := transportDiffeomorph F i.symm
  have hs {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → A') (x : V) :
      ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,F) ∞ f x ↔ HasOrbitLift π' f x := by
    rw [← j.contMDiffAt_diffeomorph_comp_iff (f := f) (x := x) (I' := 𝓘(ℝ,V)) le_rfl,
      H.smooth_iff]
    have h (y : V) (p : S) : π p = ((j ∘ f) y).val ↔ π' p = (f y).val := by
      change π p = e.symm (f y).val ↔ _
      rw [← he,e.eq_symm_apply]
    simp only [HasOrbitLift,h]
  exact ⟨⟨transportAtlas F i.symm,transport_isManifold F i.symm,hs⟩,j.symm,fun _ => rfl⟩

end Cutting.Degeneration.Transport

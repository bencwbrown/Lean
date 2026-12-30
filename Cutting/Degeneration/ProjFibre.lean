module

public import Cutting.Degeneration.ChartQuotient
public import Cutting.Degeneration.AffinePullback

/-!
# The fibre as a pullback of schemes

Every positive homogeneous f gives an affine square. The top chart is
the full preimage of D₊(f), so the affine squares glue to a pullback.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
namespace Cutting.Degeneration

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (g : 𝒜 →+*ᵍ ℬ)

set_option backward.isDefEq.respectTransparency false in
theorem proj_quotient_pullback (e : R →+* S) (hs : Function.Surjective e)
    (he : ∀ r, g (algebraMap R A r) = algebraMap S B (e r))
    (hg : ontoGrades g) (p : R) (hp : e p = 0)
    (hk : ∀ (i : ℕ) (a : A), a ∈ 𝒜 i → g a = 0 → ∃ b, b ∈ 𝒜 i ∧ a = p • b) :
    IsPullback (Proj.map g (ontoGrades_irrelevant g hg)) (projToBase ℬ)
      (projToBase 𝒜) (Spec.map (CommRingCat.ofHom e)) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Proj.affineOpenCover 𝒜).openCover ?_
  intro x
  let f : A := x.2.val
  have hf : f ∈ 𝒜 x.1.val := x.2.property
  let u := Proj.awayι 𝒜 f hf x.1.property
  let v := Proj.awayι ℬ (g f) (g.map_mem hf) x.1.property
  apply pullback_on_chart (Proj.map g (ontoGrades_irrelevant g hg)) (projToBase ℬ)
    (projToBase 𝒜) (Spec.map (CommRingCat.ofHom e)) u v
    (Spec.map (CommRingCat.ofHom (Away.map g f)))
  · exact Proj.awayι_comp_map g _ _ f hf
  · unfold v u
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen]
  · unfold v u
    rw [awayι_projToBase, awayι_projToBase]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (quotient_pushout (chartScalars 𝒜 f) e
      (Away.map g f) (chartScalars ℬ (g f)) (chart_commutes g e he f)
      hs (chart_onto g hg hf) p hp (chart_kernel g p hk hf))

end Cutting.Degeneration

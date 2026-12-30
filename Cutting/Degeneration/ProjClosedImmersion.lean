module

public import Cutting.Degeneration.Scaled
public import Cutting.Degeneration.ChartQuotient
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The projective embedding of a standard graded quotient

A degree-preserving homomorphism surjective in every grade gives a closed
immersion on Proj. We check it on the standard opens of the target. The
inverse image of each open comes with the surjection of chart rings, so
the statement includes target charts with empty inverse image.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
namespace Cutting.Degeneration

private theorem closed_on_chart {X Y U V : Scheme.{0}} (i : X ⟶ Y)
    (u : U ⟶ Y) (v : V ⟶ X) [IsOpenImmersion u] [IsOpenImmersion v]
    (j : V ⟶ U) (h : v ≫ i = j ≫ u) (hr : v.opensRange = i ⁻¹ᵁ u.opensRange)
    (hj : IsClosedImmersion j) : IsClosedImmersion (pullback.snd i u) := by
  have hv : Set.range v = Set.range (pullback.fst i u) := by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
      Scheme.Hom.opensRange_pullbackFst, hr]
  let e := IsOpenImmersion.isoOfRangeEq v (pullback.fst i u) hv
  have he : e.hom ≫ pullback.fst i u = v := IsOpenImmersion.isoOfRangeEq_hom_fac ..
  have he' : e.hom ≫ pullback.snd i u = j := by
    rw [← cancel_mono u, Category.assoc, ← pullback.condition, ← Category.assoc, he, h]
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e.hom, he']
  exact hj

namespace Scaled

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B}
  (F : Scaled 𝒜 ℬ 1)

/-- At scale one the algebra map is a graded homomorphism. -/
def graded : 𝒜 →+*ᵍ ℬ where
  toRingHom := F.hom.toRingHom
  map_mem := by
    intro m a h
    change F.hom a ∈ ℬ m
    simpa only [mul_one] using F.mem h

theorem graded_onto : ontoGrades F.graded := by
  intro i b hb
  exact F.onto i b (by rw [mul_one]; exact hb)

variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The morphism on projective spectra induced by the graded quotient. -/
def immersion : Proj ℬ ⟶ Proj 𝒜 :=
  Proj.map F.graded (ontoGrades_irrelevant _ F.graded_onto)

set_option backward.isDefEq.respectTransparency false in
theorem immersion_closed : IsClosedImmersion F.immersion := by
  let g := F.graded
  let hg := ontoGrades_irrelevant g F.graded_onto
  change IsClosedImmersion (Proj.map g hg)
  refine IsZariskiLocalAtTarget.of_openCover (Proj.affineOpenCover 𝒜).openCover ?_
  intro x
  let f := x.2.val
  have hf : f ∈ 𝒜 x.1.val := x.2.property
  apply closed_on_chart (Proj.map g hg) (Proj.awayι 𝒜 f hf x.1.property)
    (Proj.awayι ℬ (g f) (g.map_mem hf) x.1.property)
    (Spec.map (CommRingCat.ofHom (Away.map g f)))
  · exact Proj.awayι_comp_map g hg _ f hf
  · rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen]
  · exact IsClosedImmersion.spec_of_surjective _ (chart_onto g F.graded_onto hf)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem immersion_over : F.immersion ≫ projToBase 𝒜 = projToBase ℬ := by
  let g := F.graded
  let hg := ontoGrades_irrelevant g F.graded_onto
  change Proj.map g hg ≫ projToBase 𝒜 = _
  refine (Proj.mapAffineOpenCover g hg).openCover.hom_ext _ _ fun x => ?_
  let f := x.2.val
  have hf : f ∈ 𝒜 x.1.val := x.2.property
  change Proj.awayι ℬ (g f) (g.map_mem hf) x.1.property ≫ Proj.map g hg ≫ projToBase 𝒜 =
    Proj.awayι ℬ (g f) (g.map_mem hf) x.1.property ≫ projToBase ℬ
  rw [Proj.awayι_comp_map_assoc g hg _ f hf, awayι_projToBase, awayι_projToBase, ← Spec.map_comp]
  congr 1
  ext k : 2
  exact chart_commutes g (RingHom.id R) F.hom.commutes f k

end Scaled
end Cutting.Degeneration

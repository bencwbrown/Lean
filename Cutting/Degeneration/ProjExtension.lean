module

public import Cutting.Degeneration.ChartExtension
public import Cutting.Degeneration.ChartSpan
public import Cutting.Degeneration.AffinePullback
public import Cutting.Degeneration.SubalgebraProj

/-!
# Proj commutes with flat extension of scalars

Suppose the graded homomorphism g identifies B with the scalar extension
of A. On each standard open the preimage is the chart at the image of
the defining element. The chart pushouts therefore give a pullback of
schemes over the affine base.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped TensorProduct
namespace Cutting.Degeneration

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

set_option backward.isDefEq.respectTransparency false in
theorem proj_flat_baseChange {A B : Type} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (g : 𝒜 →+*ᵍ ℬ)
    (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = g a)
    (hg : ∀ r, g (algebraMap R A r) = algebraMap S B (algebraMap R S r)) :
    IsPullback (Proj.map g (baseChange_irrelevant g e he)) (projToBase ℬ)
      (projToBase 𝒜) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Proj.affineOpenCover 𝒜).openCover ?_
  intro x
  let f : A := x.2.val
  have hf : f ∈ 𝒜 x.1.val := x.2.property
  let u := Proj.awayι 𝒜 f hf x.1.property
  let v := Proj.awayι ℬ (g f) (g.map_mem hf) x.1.property
  apply pullback_on_chart (Proj.map g (baseChange_irrelevant g e he)) (projToBase ℬ)
    (projToBase 𝒜) (Spec.map (CommRingCat.ofHom (algebraMap R S))) u v
    (Spec.map (CommRingCat.ofHom (Away.map g f)))
  · exact Proj.awayι_comp_map g _ _ f hf
  · unfold v u
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen]
  · unfold v u
    rw [awayι_projToBase, awayι_projToBase]
    exact isPullback_SpecMap_of_isPushout _ _ _ _
      (chart_extension_pushout g e he hg f (baseChange_chart_span g e he hf))

/-- Package the map and its universal property for graded subalgebras. -/
def subProjExtension {P Q : Type} [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra S Q] (D : Subalgebra R P) (E : Subalgebra S Q)
    (𝒜 : ℕ → Submodule R D) (ℬ : ℕ → Submodule S E) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (g : 𝒜 →+*ᵍ ℬ) (e : S ⊗[R] ↥D ≃ₐ[S] ↥E) (he : ∀ a, e (1 ⊗ₜ[R] a) = g a)
    (hg : ∀ r, g (algebraMap R D r) = algebraMap S E (algebraMap R S r)) :
    {p : Proj ℬ ⟶ Proj 𝒜 // IsPullback p (subProj E ℬ) (subProj D 𝒜)
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))} :=
  ⟨_, proj_flat_baseChange (R := R) (S := S) (A := ↥D) (B := ↥E) g e he hg⟩

end Cutting.Degeneration

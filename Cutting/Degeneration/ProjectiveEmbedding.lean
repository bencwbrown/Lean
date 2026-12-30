module

public import Cutting.Degeneration.ScaledIso
public import Cutting.Degeneration.ProjClosedImmersion
public import Cutting.Degeneration.LinearPresentation

/-!
# Closed immersions into projective space over an affine base

We use the ordinary projective space over R, the projective spectrum
of a polynomial ring in n+1 variables with their total degree grading.
Projectivity over Spec R is witnessed by a closed immersion into such
a space whose composite with the projection is the given morphism.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev projectiveSpace (R : Type) [CommRing R] (n : ℕ) :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) R)

abbrev projectiveSpaceToBase (R : Type) [CommRing R] (n : ℕ) :
    projectiveSpace R n ⟶ Spec (CommRingCat.of R) :=
  projToBase (MvPolynomial.homogeneousSubmodule (Fin (n+1)) R)

/-- Existence of a projective embedding over the specified affine base. -/
def ProjectiveOver {R : Type} [CommRing R] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ projectiveSpace R n), IsClosedImmersion j ∧
    j ≫ projectiveSpaceToBase R n = π

theorem ProjectiveOver.of_iso {R : Type} [CommRing R] {X Y : Scheme.{0}}
    {π : X ⟶ Spec (CommRingCat.of R)} {ρ : Y ⟶ Spec (CommRingCat.of R)}
    (e : X ≅ Y) (he : e.hom ≫ ρ = π) (h : ProjectiveOver ρ) : ProjectiveOver π := by
  obtain ⟨n, j, hj, hj'⟩ := h
  exact ⟨n, e.hom ≫ j, inferInstance, by rw [Category.assoc, hj', he]⟩

namespace Scaled

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {N : ℕ} (F : Scaled 𝒜 ℬ N) (hi : Function.Injective F.hom)
  {n : ℕ} (x : Fin (n+1) → A) (hx : ∀ i, x i ∈ 𝒜 1) (ht : Algebra.adjoin R (Set.range x) = ⊤)

/-- The embedding is the actual composite through the regraded algebra. -/
def embedding (hi : Function.Injective F.hom) (x : Fin (n+1) → A) (hx : ∀ i, x i ∈ 𝒜 1)
    (ht : Algebra.adjoin R (Set.range x) = ⊤) :
    Proj ℬ ⟶ projectiveSpace R n :=
  (F.projIso hi).hom ≫ (linearPresentation 𝒜 x hx ht).immersion

theorem embedding_closed : IsClosedImmersion (F.embedding hi x hx ht) := by
  have := (linearPresentation 𝒜 x hx ht).immersion_closed
  unfold embedding
  infer_instance

@[reassoc]
theorem embedding_over :
    F.embedding hi x hx ht ≫ projectiveSpaceToBase R n = projToBase ℬ := by
  rw [embedding, Category.assoc, projectiveSpaceToBase, immersion_over, projIso_over]

/-- Retain the choice of coordinates and the formula for the closed immersion.
The coordinates map to elements of degree N in B. -/
def EmbedsBy (hi : Function.Injective F.hom) : Prop :=
  ∃ (n : ℕ) (x : Fin (n+1) → A) (hx : ∀ i, x i ∈ 𝒜 1)
    (ht : Algebra.adjoin R (Set.range x) = ⊤),
    (∀ i, F.hom (x i) ∈ ℬ N) ∧ IsClosedImmersion (F.embedding hi x hx ht) ∧
    F.embedding hi x hx ht ≫ projectiveSpaceToBase R n = projToBase ℬ

theorem embedsBy_of_generated (hi : Function.Injective F.hom) (s : Finset A)
    (hs : ∀ a ∈ s, a ∈ 𝒜 1) (hs' : Algebra.adjoin R (s : Set A) = ⊤) : F.EmbedsBy hi := by
  obtain ⟨n, x, hx, ht⟩ := finite_coordinates 𝒜 s hs hs'
  exact ⟨n, x, hx, ht, fun i => by simpa only [one_mul] using F.mem (hx i),
    F.embedding_closed hi x hx ht, F.embedding_over hi x hx ht⟩

theorem EmbedsBy.projective {F : Scaled 𝒜 ℬ N} {hi : Function.Injective F.hom}
    (h : F.EmbedsBy hi) : ProjectiveOver (projToBase ℬ) := by
  obtain ⟨n, x, hx, ht, _, hc, ho⟩ := h
  exact ⟨n, F.embedding hi x hx ht, hc, ho⟩

end Scaled
end Cutting.Degeneration

module

public import Cutting.Degeneration.Veronese
public import Cutting.Degeneration.VeroneseGeneration
public import Cutting.Degeneration.ProjectiveEmbedding

/-!
# Projectivity of Proj via a sufficiently divisible Veronese

For every positive N the canonical map from Proj B to Proj B⁽ᴺ⁾
is an isomorphism over R. For all positive multiples of a single D,
the latter scheme embeds in projective space by its degree-one
coordinates. These are homogeneous elements of the original degree N.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] (N : ℕ) (hN : 0 < N)

/-- The canonical comparison for every positive degree, without finite generation. -/
def veroneseProjIso (hN : 0 < N) : Proj ℬ ≅ Proj (veroneseGrade ℬ N hN) :=
  (veroneseScaled ℬ N hN).projIso (veroneseScaled_injective ℬ N hN)

@[reassoc]
theorem veroneseProjIso_over :
    (veroneseProjIso ℬ N hN).hom ≫
      projToBase (A := ↥(veronese ℬ N)) (R := R) (veroneseGrade ℬ N hN) = projToBase ℬ :=
  (veroneseScaled ℬ N hN).projIso_over (veroneseScaled_injective ℬ N hN)

/-- The degree-N coordinates give a projective embedding for every positive multiple of D. -/
def VeroneseEmbeddings : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ (N : ℕ) (hN : 0 < N), D ∣ N →
    (veroneseScaled ℬ N hN).EmbedsBy (veroneseScaled_injective ℬ N hN)

theorem VeroneseEmbeddings.projective (h : VeroneseEmbeddings ℬ) :
    ProjectiveOver (projToBase ℬ) := by
  obtain ⟨D, hD, he⟩ := h
  exact (he D hD (dvd_refl D)).projective

variable [Algebra.FiniteType R B] (h₀ : Function.Bijective (algebraMap R (ℬ 0)))

include h₀ in
theorem exists_standard_veronese :
    ∃ D : ℕ, 0 < D ∧ ∀ (N : ℕ) (hN : 0 < N), D ∣ N →
      ∃ t : Finset (veronese ℬ N), (∀ x ∈ t, x ∈ veroneseGrade ℬ N hN 1) ∧
        Algebra.adjoin R (t : Set (veronese ℬ N)) = ⊤ := by
  obtain ⟨D, hD, h⟩ := exists_veronese_generators ℬ h₀
  refine ⟨D, hD, fun k hk hdk => ?_⟩
  obtain ⟨s, hs, hs'⟩ := h k hk hdk
  exact veronese_generated_in_one ℬ k hk s hs hs'

include h₀ in
/-- A projective embedding through each sufficiently divisible Veronese. -/
theorem veronese_embeddings : VeroneseEmbeddings ℬ := by
  obtain ⟨D, hD, h⟩ := exists_standard_veronese ℬ h₀
  refine ⟨D, hD, fun k hk hdk => ?_⟩
  obtain ⟨s, hs, hs'⟩ := h k hk hdk
  exact (veroneseScaled ℬ k hk).embedsBy_of_generated
    (veroneseScaled_injective ℬ k hk) s hs hs'

include h₀ in
/-- For a finite type graded R-algebra with B₀ = R, Proj B is projective over R. -/
theorem projToBase_projective : ProjectiveOver (projToBase ℬ) :=
  VeroneseEmbeddings.projective ℬ (veronese_embeddings ℬ h₀)

end Cutting.Degeneration

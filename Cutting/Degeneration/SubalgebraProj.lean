module

public import Cutting.Degeneration.ProjFibre

/-!
# Proj for gradings on subalgebras

The ray lives in a subalgebra of the tagged pair quotient. We make the
ambient algebra explicit here so that the submodule and ring instances
agree before specialising to the pair quotient. Each square stores the
map on Proj together with its pullback property.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
  (D : Subalgebra R T) (𝒜 : ℕ → Submodule R D) [GradedAlgebra 𝒜]

abbrev subProj := projToBase (A := ↥D) (R := R) 𝒜

theorem subProj_flat [IsDomain R] [IsBezout R] [Module.Flat R D] : Flat (subProj D 𝒜) :=
  projToBase_flat (A := ↥D) (R := R) 𝒜

theorem subProj_proper [Algebra.FiniteType R D]
    (h₀ : Function.Bijective (algebraMap R (𝒜 0))) : IsProper (subProj D 𝒜) :=
  projToBase_proper (A := ↥D) (R := R) 𝒜 h₀

variable {S B : Type} [CommRing S] [CommRing B] [Algebra S B]

def subProjSquare (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] (g : 𝒜 →+*ᵍ ℬ)
    (e : R →+* S) (hs : Function.Surjective e)
    (he : ∀ r, g (algebraMap R D r) = algebraMap S B (e r))
    (hg : ∀ (i : ℕ) (b : B), b ∈ ℬ i → ∃ a, a ∈ 𝒜 i ∧ g a = b)
    (p : R) (hp : e p = 0)
    (hk : ∀ (i : ℕ) (a : D), a ∈ 𝒜 i → g a = 0 → ∃ b, b ∈ 𝒜 i ∧ a = p • b) :
    {j : Proj ℬ ⟶ Proj 𝒜 // IsPullback j (projToBase ℬ) (subProj D 𝒜)
      (Spec.map (CommRingCat.ofHom e))} :=
  ⟨_, proj_quotient_pullback (R := R) (S := S) (A := ↥D) (B := B) (𝒜 := 𝒜) (ℬ := ℬ)
    g e hs he hg p hp hk⟩

def subProjSquareToSub (E : Subalgebra S B) (ℬ : ℕ → Submodule S E) [GradedAlgebra ℬ]
    (g : 𝒜 →+*ᵍ ℬ) (e : R →+* S) (hs : Function.Surjective e)
    (he : ∀ r, g (algebraMap R D r) = algebraMap S E (e r))
    (hg : ∀ (i : ℕ) (b : E), b ∈ ℬ i → ∃ a, a ∈ 𝒜 i ∧ g a = b)
    (p : R) (hp : e p = 0)
    (hk : ∀ (i : ℕ) (a : D), a ∈ 𝒜 i → g a = 0 → ∃ b, b ∈ 𝒜 i ∧ a = p • b) :
    {j : Proj ℬ ⟶ Proj 𝒜 // IsPullback j (subProj E ℬ) (subProj D 𝒜)
      (Spec.map (CommRingCat.ofHom e))} :=
  subProjSquare (S := S) (B := ↥E) D 𝒜 ℬ g e hs he hg p hp hk

end Cutting.Degeneration

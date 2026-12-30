module

public import Cutting.Degeneration.RelativeProj

/-!
# Homogeneous maps with a change of degree

The inclusion of a Veronese multiplies degrees by N. It maps each piece
onto the corresponding piece of the ambient algebra. A presentation of
the Veronese by a polynomial ring has the same properties with N = 1.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

structure Scaled {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule R B) (N : ℕ) where
  hom : A →ₐ[R] B
  pos : 0 < N
  mem : ∀ {m : ℕ} {a : A}, a ∈ 𝒜 m → hom a ∈ ℬ (m * N)
  onto : ∀ (m : ℕ) (b : B), b ∈ ℬ (m * N) → ∃ a, a ∈ 𝒜 m ∧ hom a = b

end Cutting.Degeneration

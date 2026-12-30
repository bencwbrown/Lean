module

public import Cutting.Hypertoric.ProductSections
public import Cutting.Hypertoric.PositiveRay
public import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Extending product sections (Part II, Theorem 5.6(i))

The reducing torus fixes the affine coordinate. Each coefficient therefore
extends by Proposition 5.1, and together they give a polynomial on the product.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J
local notation "U" => semistableOpen J iota lam
local notation "B" => Regular (semistableOpen J iota lam)
local notation "T" => Regular (cylinder (semistableOpen J iota lam))

/-- Restriction of a polynomial on Spec R × 𝔸¹ to the cylinder over u. -/
abbrev cylinderBase {R : Type*} [CommRing R] (u : TopologicalSpace.Opens (PrimeSpectrum R)) :
    R[X] →+* Regular (cylinder u) := algebraMap R[X] _

theorem extend_productSection [Infinite K] [(extendedIdeal J).IsPrime]
    (hsep : SeparatesWeights K Y) (m : ℕ) {s : T} (hs : s ∈ productSections J iota lam m) :
    ∃ p : (Q)[X], cylinderBase U p = s := by
  obtain ⟨q, rfl⟩ := polynomialSection_surjective J iota lam s
  have hq := (mem_productSections_iff J iota lam m q).mp hs
  have hlift : q ∈ (mapRingHom (algebraMap Q B)).range := by
    apply (mem_map_range _).mpr
    intro j
    obtain ⟨a, ⟨_, ha⟩, _⟩ := extend_section J iota lam hsep m (hq j)
    exact ⟨a, ha⟩
  obtain ⟨p, hp⟩ := hlift
  exact ⟨p, (cylinderMap_base U p).symm.trans (congrArg (cylinderMap U) hp)⟩

end Cutting.Hypertoric

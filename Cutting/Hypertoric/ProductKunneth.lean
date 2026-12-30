module

public import Cutting.Hypertoric.ProductSections
public import Cutting.Hypertoric.SectionTensor

/-!
# The product formula for sections (Part II, Lemma 5.5)

Taking the reducing character space commutes with adjoining the auxiliary
variable. The isomorphism below uses the frame 1_d^m on the second factor.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial TensorProduct

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "U" => semistableOpen J iota lam
local notation "B" => Regular (semistableOpen J iota lam)

variable [(extendedIdeal J).IsPrime] [Infinite K] (m : ℕ)

/-- The polynomial coefficient model of the product. -/
def productCoefficientEquiv :
    coefficientSpace (descentSections J iota lam m) ≃ₗ[K] productSections J iota lam m :=
  (Submodule.equivMapOfInjective (polynomialSection J iota lam).toLinearMap
    (polynomialSection_injective J iota lam) _).trans (LinearEquiv.ofEq _ _ (by
      ext s
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact (mem_productSections_iff J iota lam m p).mpr hp
      · intro hs
        obtain ⟨p, rfl⟩ := polynomialSection_surjective J iota lam s
        exact ⟨p, (mem_productSections_iff J iota lam m p).mp hs, rfl⟩))

/-- Künneth in degree zero for the external product with the linearised
trivial line, at any common tensor degree m. -/
def productKunneth :
    (descentSections J iota lam m) ⊗[K] K[X] ≃ₗ[K] productSections J iota lam m :=
  (sectionTensorEquiv (descentSections J iota lam m)).trans
    (productCoefficientEquiv J iota lam m)

theorem productKunneth_tmul (s : descentSections J iota lam m) (p : K[X]) :
    (productKunneth J iota lam m (s ⊗ₜ[K] p)).val =
      cylinderPull U s.val * polynomialSection J iota lam (p.map (algebraMap K B)) := by
  change cylinderMap U (sectionTensorEquiv (descentSections J iota lam m)
    (s ⊗ₜ[K] p)).val = _
  rw [sectionTensorEquiv_tmul, map_mul, cylinderMap_C]
  rfl

theorem productKunneth_tmul_X_pow (s : descentSections J iota lam m) (j : ℕ) :
    (productKunneth J iota lam m (s ⊗ₜ[K] (X ^ j))).val =
      polynomialSection J iota lam (monomial j s.val) := by
  change polynomialSection J iota lam (sectionTensorEquiv (descentSections J iota lam m)
    (s ⊗ₜ[K] (X ^ j))).val = _
  rw [sectionTensorEquiv_tmul_X_pow]

end Cutting.Hypertoric

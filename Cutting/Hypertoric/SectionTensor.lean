module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The auxiliary tensor factor (Part II, Lemma 5.5)

At a fixed tensor degree, trivialising the auxiliary line gives the
polynomial factor K[y]. Expanding a tensor in powers of y identifies
E ⊗ K[y] with the polynomials whose coefficients belong to E. The
section space E may be infinite dimensional.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial TensorProduct

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] (E : Submodule K R)

/-- The polynomials with coefficients in the given space of sections. -/
def coefficientSpace : Submodule K R[X] where
  carrier := {p | ∀ j : ℕ, p.coeff j ∈ E}
  zero_mem' j := by rw [coeff_zero]; exact E.zero_mem
  add_mem' hp hq j := by rw [coeff_add]; exact E.add_mem (hp j) (hq j)
  smul_mem' c _ hp j := by rw [AddMonoidAlgebra.coeff_smul_apply]; exact E.smul_mem c (hp j)

theorem mem_coefficientSpace_iff (p : R[X]) :
    p ∈ coefficientSpace E ↔ ∀ j : ℕ, p.coeff j ∈ E := Iff.rfl

/-- Assemble finitely many coefficients in E as a polynomial over R. -/
def assembleCoefficients : (ℕ →₀ E) →ₗ[K] R[X] :=
  (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap.comp
    (Finsupp.mapRange.linearMap E.subtype)

theorem assembleCoefficients_coeff (a : ℕ →₀ E) (j : ℕ) :
    (assembleCoefficients E a).coeff j = (a j).val := rfl

def coefficientSpaceEquiv : (ℕ →₀ E) ≃ₗ[K] coefficientSpace E :=
  LinearEquiv.ofBijective
    ((assembleCoefficients E).codRestrict (coefficientSpace E)
      (fun a j => (a j).property)) (by
        constructor
        · intro a b h
          ext j
          exact congrArg (fun p : coefficientSpace E => p.val.coeff j) h
        · intro p
          let a : ℕ →₀ E := Finsupp.onFinset p.val.support
            (fun j => ⟨p.val.coeff j, p.property j⟩)
            (fun _ hj => mem_support_iff.mpr (fun hz => hj (Subtype.ext hz)))
          refine ⟨a, Subtype.ext ?_⟩
          ext j
          exact assembleCoefficients_coeff E a j)

/-- Expansion in the basis 1, y, y², … of the auxiliary polynomial ring. -/
def sectionTensorEquiv : E ⊗[K] K[X] ≃ₗ[K] coefficientSpace E :=
  TensorProduct.congr (LinearEquiv.refl K E) (AddMonoidAlgebra.coeffLinearEquiv K) ≪≫ₗ
    TensorProduct.finsuppRight K K E K ℕ ≪≫ₗ
    Finsupp.mapRange.linearEquiv (TensorProduct.rid K E) ≪≫ₗ
    coefficientSpaceEquiv E

theorem sectionTensorEquiv_tmul_coeff (s : E) (p : K[X]) (j : ℕ) :
    (sectionTensorEquiv E (s ⊗ₜ[K] p)).val.coeff j = (p.coeff j) • s.val := by
  change ((TensorProduct.rid K E)
    ((TensorProduct.finsuppRight K K E K ℕ)
      (TensorProduct.congr (LinearEquiv.refl K E) (AddMonoidAlgebra.coeffLinearEquiv K)
        (s ⊗ₜ[K] p)) j)).val = _
  rw [TensorProduct.congr_tmul, TensorProduct.finsuppRight_apply_tmul_apply,
    TensorProduct.rid_tmul]
  rfl

/-- A pure tensor s ⊗ p(y) becomes the product s p(y). -/
theorem sectionTensorEquiv_tmul (s : E) (p : K[X]) :
    (sectionTensorEquiv E (s ⊗ₜ[K] p)).val = C s.val * p.map (algebraMap K R) := by
  ext j
  rw [sectionTensorEquiv_tmul_coeff, coeff_C_mul, coeff_map, Algebra.smul_def, mul_comm]

theorem sectionTensorEquiv_tmul_X_pow (s : E) (j : ℕ) :
    (sectionTensorEquiv E (s ⊗ₜ[K] (X ^ j))).val = monomial j s.val := by
  rw [sectionTensorEquiv_tmul, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

end Cutting.Hypertoric


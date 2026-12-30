module

public import Cutting.Hypertoric.WeightSpace
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Intersecting the extended ideal with one weight space

Part II, §6.1, between (38) and (39). The only property of the equations
needed here is that they come from the h variables. Linearity and independence
enter later, when identifying the quotient with a polynomial algebra.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial

variable {ι K : Type*} [Fintype ι] [Field K]

/-- J extended from B₀ to the original polynomial ring P. -/
def extendedIdeal (J : Ideal (MvPolynomial ι K)) : Ideal (MvPolynomial (ι ⊕ ι) K) :=
  J.map (hMap K).toRingHom

/-- Even when the multiplier is an arbitrary polynomial in z and w, taking the
coefficient of pₓ leaves the corresponding element of J as a factor. -/
theorem extract_mem_ideal (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ)
    {p : MvPolynomial (ι ⊕ ι) K} (hp : p ∈ extendedIdeal J) :
    extractWeight K ℓ p ∈ J := by
  change p ∈ Submodule.span (MvPolynomial (ι ⊕ ι) K) ((hMap K) '' (J : Set _)) at hp
  induction hp using Submodule.closure_induction with
  | zero => rw [map_zero]; exact J.zero_mem
  | add p q _ _ hp hq => rw [map_add]; exact J.add_mem hp hq
  | smul_mem r p hp =>
    obtain ⟨f, hf, rfl⟩ := hp
    rw [smul_eq_mul, mul_comm, extractWeight_mul, mul_comm]
    exact J.mul_mem_left _ hf

theorem insert_mem_extendedIdeal_iff (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ)
    (f : MvPolynomial ι K) : insertWeight K ℓ f ∈ extendedIdeal J ↔ f ∈ J := by
  constructor
  · intro h
    simpa only [extract_insert] using extract_mem_ideal J ℓ h
  · intro h
    rw [insertWeight_apply]
    exact (extendedIdeal J).mul_mem_left _ (Ideal.mem_map_of_mem (hMap K).toRingHom h)

/-- JP ∩ Pₓ = pₓ J as subspaces of P. -/
theorem ideal_inter_weightSpace (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ) :
    (extendedIdeal J).restrictScalars K ⊓ weightSpace K ℓ =
      (J.restrictScalars K).map (insertWeight K ℓ) := by
  rw [← range_insertWeight]
  ext p
  constructor
  · rintro ⟨hp, f, rfl⟩
    exact ⟨f, (insert_mem_extendedIdeal_iff J ℓ f).mp hp, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨(insert_mem_extendedIdeal_iff J ℓ f).mpr hf, f, rfl⟩

/-- The class of pₓ f(h) in the ambient quotient. -/
def weightClass (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ) :
    MvPolynomial ι K →ₗ[K] (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :=
  (Ideal.Quotient.mkₐ K (extendedIdeal J)).toLinearMap.comp (insertWeight K ℓ)

theorem weightClass_zero_iff (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ)
    (f : MvPolynomial ι K) : weightClass J ℓ f = 0 ↔ f ∈ J :=
  Ideal.Quotient.eq_zero_iff_mem.trans (insert_mem_extendedIdeal_iff J ℓ f)

theorem weightClass_ker (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ) :
    LinearMap.ker (weightClass J ℓ) = J.restrictScalars K := by
  ext f
  exact weightClass_zero_iff J ℓ f

/-- The weight space in the quotient is the image of the original Pₓ. -/
def reducedWeightSpace (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ) :
    Submodule K (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :=
  (weightSpace K ℓ).map (Ideal.Quotient.mkₐ K (extendedIdeal J)).toLinearMap

theorem range_weightClass (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ) :
    LinearMap.range (weightClass J ℓ) = reducedWeightSpace J ℓ := by
  rw [reducedWeightSpace, ← range_insertWeight, weightClass, LinearMap.range_comp]

/-- The canonical isomorphism B₀ / J ≃ (P / JP)ₓ. -/
def reducedWeightEquiv (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ) :
    (MvPolynomial ι K ⧸ J) ≃ₗ[K] reducedWeightSpace J ℓ :=
  (Submodule.quotEquivOfEq _ _ (weightClass_ker J ℓ).symm).trans
    ((weightClass J ℓ).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (range_weightClass J ℓ)))

theorem reducedWeightEquiv_mk (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ) (f : MvPolynomial ι K) :
    (reducedWeightEquiv J ℓ (Ideal.Quotient.mk J f)).val = weightClass J ℓ f := rfl

end Cutting.Hypertoric

module

public import Cutting.Hypertoric.MomentReduction
public import Cutting.Hypertoric.LinearQuotient
public import Cutting.Hypertoric.PolynomialBasis

/-!
# The filtered weight space in the moment-map quotient

We start with the images of the original monomials zᵃwᵇ of w-degree at most d.
Removing pₓ shifts the bound by the slack. Projection and the choice of linear
representatives respect the remaining bound in both directions. This gives the
basis (39) in the quotient, with the unique power of y suppressed.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Subspace of the actual quotient, defined before choosing any complementary forms. -/
def filteredWeight (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ) (d : ℕ) :
    Submodule K (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :=
  (restrictSupport K {m | difference m = ℓ ∧ rotationDegree m ≤ d}).map
    (Ideal.Quotient.mkₐ K (extendedIdeal J)).toLinearMap

theorem insertWeight_degreePiece (K : Type*) [Field K] (ℓ : ι → ℤ) (d : ℕ) :
    (degreePiece K ι (slack ℓ) d).map (insertWeight K ℓ) =
      restrictSupport K {m | difference m = ℓ ∧ rotationDegree m ≤ d} := by
  rw [degreePiece_eq_span, Submodule.map_span, restrictSupport_eq_span]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨minimalExp ℓ + diagonalExp s, ⟨?_, ?_⟩, (insertWeight_monomial K ℓ s 1).symm⟩
    · simp [difference_add]
    · rw [rotationDegree_normal]
      exact hs
  · rintro ⟨m, ⟨hm, hd⟩, rfl⟩
    have he := recover_exponents hm
    refine ⟨_, ⟨commonExp m, ?_, rfl⟩, ?_⟩
    · change slack ℓ + (commonExp m).degree ≤ d
      rw [← rotationDegree_normal, he]
      exact hd
    · rw [insertWeight_monomial, he]

theorem filteredWeight_eq_map (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ) (d : ℕ) :
    filteredWeight J ℓ d = (degreePiece K ι (slack ℓ) d).map (weightClass J ℓ) := by
  rw [weightClass, Submodule.map_comp, insertWeight_degreePiece]
  rfl

theorem filteredWeight_below (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ)
    {d : ℕ} (h : d < slack ℓ) : filteredWeight J ℓ d = ⊥ := by
  have hzero : degreePiece K ι (slack ℓ) d = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    simpa using (mem_degreePiece_iff_totalDegree.mp hf).resolve_right (by omega)
  rw [filteredWeight_eq_map, hzero, Submodule.map_bot]

variable {ρ : Type*} [Fintype ρ] {g : ρ → ι →₀ K} {n : ℕ}
  (hg : LinearIndependent K g) (hdim : Fintype.card ι = Fintype.card ρ + n)

/-- Evaluate the remaining q variables at their linear representatives, then
multiply by pₓ and pass to P / JP. -/
def normalClass (ℓ : ι → ℤ) :
    MvPolynomial (Fin n) K →ₗ[K] (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)) :=
  (weightClass (momentIdeal g) ℓ).comp (momentLift hg hdim).toLinearMap

theorem normalClass_injective (ℓ : ι → ℤ) : Function.Injective (normalClass hg hdim ℓ) := by
  intro p q hpq
  have h : normalClass hg hdim ℓ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  have hz := (momentProjection_eq_zero_iff hg hdim _).mpr
    ((weightClass_zero_iff (momentIdeal g) ℓ (momentLift hg hdim (p - q))).mp h)
  rw [momentProjection_momentLift] at hz
  exact sub_eq_zero.mp hz

theorem normalClass_projection (ℓ : ι → ℤ) :
    (normalClass hg hdim ℓ).comp (momentProjection hg hdim).toLinearMap =
      weightClass (momentIdeal g) ℓ := by
  apply LinearMap.ext
  intro f
  change weightClass (momentIdeal g) ℓ (momentLift hg hdim (momentProjection hg hdim f)) = _
  rw [← sub_eq_zero, ← map_sub, weightClass_zero_iff, ← momentProjection_eq_zero_iff hg hdim,
    map_sub, momentProjection_momentLift, sub_self]

theorem map_filteredPiece (ℓ : ι → ℤ) (d : ℕ) :
    (filteredPiece K n (slack ℓ) d).map (normalClass hg hdim ℓ) =
      filteredWeight (momentIdeal g) ℓ d := by
  have h := map_degreePiece_eq (momentProjection hg hdim) (momentLift hg hdim)
    (totalDegree_momentProjection_le hg hdim) (totalDegree_momentLift_le hg hdim)
    (momentProjection_momentLift hg hdim) (slack ℓ) d
  rw [filteredWeight_eq_map, ← normalClass_projection hg hdim, Submodule.map_comp, h]

/-- The isomorphism at each filtration level, including an empty weight space. -/
def filteredWeightEquiv (ℓ : ι → ℤ) (d : ℕ) :
    filteredPiece K n (slack ℓ) d ≃ₗ[K] filteredWeight (momentIdeal g) ℓ d :=
  (Submodule.equivMapOfInjective _ (normalClass_injective hg hdim ℓ) _).trans
    (LinearEquiv.ofEq _ _ (map_filteredPiece hg hdim ℓ d))

/-- Equation (39) transported into the original quotient. -/
def residualBasis (ℓ : ι → ℤ) (d : ℕ) :
    Module.Basis (BasisIndex n (slack ℓ) d) K (filteredWeight (momentIdeal g) ℓ d) :=
  (filteredPieceBasis K n (slack ℓ) d).map (filteredWeightEquiv hg hdim ℓ d)

theorem residualBasis_apply (ℓ : ι → ℤ) (d : ℕ) (t : BasisIndex n (slack ℓ) d) :
    (residualBasis hg hdim ℓ d t).val =
      weightClass (momentIdeal g) ℓ
        (momentLift hg hdim (monomial (dropY n (slack ℓ) d t).val 1)) := by
  rw [residualBasis, Module.Basis.map_apply]
  change normalClass hg hdim ℓ (filteredPieceBasis K n (slack ℓ) d t).val = _
  rw [filteredPieceBasis_apply]
  rfl

include hg hdim in
theorem finiteDimensional_filteredWeight (ℓ : ι → ℤ) (d : ℕ) :
    FiniteDimensional K (filteredWeight (momentIdeal g) ℓ d) :=
  Module.Finite.of_basis (residualBasis hg hdim ℓ d)

include hg hdim in
/-- The multiplicity formula in Theorem 6.1 for the filtered semi-invariant model. -/
theorem finrank_filteredWeight (ℓ : ι → ℤ) (d : ℕ) :
    Module.finrank K (filteredWeight (momentIdeal g) ℓ d) =
      if slack ℓ ≤ d then (d - slack ℓ + n).choose n else 0 := by
  rw [Module.finrank_eq_nat_card_basis (residualBasis hg hdim ℓ d), card_basisIndex]

end Cutting.Hypertoric

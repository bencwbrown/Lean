module

public import Cutting.Hypertoric.FilteredQuotient
public import Cutting.Hypertoric.Rotation

/-!
# Rotation weights of the normal forms in Part II, equation (39)

Each complementary linear form qᵢ in the moment variables contributes
one unit of fibre-rotation weight. Its exponent contributes equally to
the cut degree, leaving the unused degree for y.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial

variable {ι ρ K : Type*} [Fintype ι] [Fintype ρ] [Field K] {g : ρ → ι →₀ K} {n : ℕ}
  (hg : LinearIndependent K g) (hdim : Fintype.card ι = Fintype.card ρ + n)

local notation "J" => momentIdeal g

/-- The chosen qᵢ as a function on the affine moment fibre. -/
def qClass (i : Fin n) : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J :=
  Ideal.Quotient.mk (extendedIdeal J) (hMap K (momentLift hg hdim (X i)))

variable (ℓ : ι → ℤ) (d : ℕ) (t : BasisIndex n (slack ℓ) d)

/-- The basis vector before adjoining the unique power of y. -/
theorem residualBasis_eq_prod :
    (residualBasis hg hdim ℓ d t).val =
      chartMonomial J ℓ * ∏ i : Fin n, qClass hg hdim i ^ (dropY n (slack ℓ) d t).val i := by
  rw [residualBasis_apply, weightClass_eq_chartMonomial_mul, monic_monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [map_prod, map_pow, qClass]

/-- The auxiliary exponent is absent from the residual rotation weight. -/
theorem rotationPull_residualBasis (c : Kˣ) :
    rotationPull g c (residualBasis hg hdim ℓ d t).val =
      ((c : K) ^ (slack ℓ + (dropY n (slack ℓ) d t).val.degree)) •
        (residualBasis hg hdim ℓ d t).val := by
  rw [residualBasis_apply]
  exact rotationPull_weightClass g c ℓ
    (momentLift_homogeneous hg hdim (isHomogeneous_monomial 1 rfl))

end Cutting.Hypertoric

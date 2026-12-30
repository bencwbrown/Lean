module

public import Cutting.Hypertoric.TorusCharacters

/-!
# Residual pullback on semi-invariants

In the convention of Part II, §2.2 and Proposition 5.1, the fibre map
on the m-th tensor power has character mλ. Pullback uses its inverse,
so a polynomial of exponent difference ℓ contributes character ℓ − mλ.
On the semi-invariants of character mν this belongs to the residual
lattice ker ι*. Consequently the action depends only on the restriction
of the ambient torus point to that lattice.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial Multiplicative

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)
  (m n : ℕ) (t u : Multiplicative (ι → ℤ) →* Kˣ)

/-- Pullback along the ambient torus action, twisted by the inverse fibre map. -/
def ambientPull : Module.End K (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :=
  (t (ofAdd (-(m • lam))) : K) • (torusPull J (AddMonoidHom.id _) t).toLinearMap

theorem ambientPull_apply (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :
    ambientPull J lam m t p =
      (t (ofAdd (-(m • lam))) : K) • torusPull J (AddMonoidHom.id _) t p := rfl

theorem ambientPull_one (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :
    ambientPull J lam m 1 p = p := by
  simp [ambientPull_apply, torusPull_one]

theorem ambientPull_mul (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :
    ambientPull J lam m (t * u) p = ambientPull J lam m t (ambientPull J lam m u p) := by
  rw [ambientPull_apply, ambientPull_apply, ambientPull_apply, torusPull_mul,
    MonoidHom.mul_apply, Units.val_mul, map_smul, mul_smul]

/-- The pullbacks respect multiplication across tensor powers. -/
theorem ambientPull_product (p q : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :
    ambientPull J lam (m + n) t (p * q) =
      ambientPull J lam m t p * ambientPull J lam n t q := by
  rw [ambientPull_apply, ambientPull_apply, ambientPull_apply, map_mul, add_smul, neg_add,
    ofAdd_add, map_mul, Units.val_mul, mul_smul, smul_mul_assoc, mul_smul_comm]

theorem ambientPull_monomial (d : (ι ⊕ ι) →₀ ℕ) (a : K) :
    ambientPull J lam m t (Ideal.Quotient.mk (extendedIdeal J) (monomial d a)) =
      (t (ofAdd (difference d - m • lam)) : K) •
        Ideal.Quotient.mk (extendedIdeal J) (monomial d a) := by
  rw [ambientPull_apply, torusPull_mk, polynomialPull_monomial, AddMonoidHom.id_apply]
  let q := Ideal.Quotient.mkₐ K (extendedIdeal J)
  change _ • q (_ • monomial d a) = _
  rw [map_smul, smul_smul, ← Units.val_mul, ← map_mul, ← ofAdd_add, add_comm,
    ← sub_eq_add_neg]
  rfl

/-- In particular ℓ = mλ + π*x gives the positive residual weight x. -/
theorem ambientPull_weightClass (ℓ : ι → ℤ) (f : MvPolynomial ι K) :
    ambientPull J lam m t (weightClass J ℓ f) =
      (t (ofAdd (ℓ - m • lam)) : K) • weightClass J ℓ f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, smul_add]
  | monomial d a =>
    change ambientPull J lam m t (Ideal.Quotient.mk (extendedIdeal J)
      (insertWeight K ℓ (monomial d a))) =
        _ • Ideal.Quotient.mk (extendedIdeal J) (insertWeight K ℓ (monomial d a))
    rw [insertWeight_monomial, ambientPull_monomial, difference_add, difference_minimalExp,
      difference_diagonalExp, add_zero]

theorem ambientPull_mem {p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J}
    (hp : p ∈ semiInvariant J iota (m • iota lam)) :
    ambientPull J lam m t p ∈ semiInvariant J iota (m • iota lam) := by
  rw [semiInvariant_eq_span] at hp ⊢
  induction hp using Submodule.span_induction with
  | mem p h =>
    have hp := Submodule.subset_span (R := K) h
    obtain ⟨d, _, rfl⟩ := h
    rw [ambientPull_monomial]
    exact Submodule.smul_mem _ _ hp
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- Two lifts of the same residual torus point act identically on each
graded piece of the semi-invariant ring. -/
theorem ambientPull_congr (htu : ∀ ℓ ∈ iota.ker, t (ofAdd ℓ) = u (ofAdd ℓ))
    {p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J}
    (hp : p ∈ semiInvariant J iota (m • iota lam)) :
    ambientPull J lam m t p = ambientPull J lam m u p := by
  rw [semiInvariant_eq_span] at hp
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨d, hd, rfl⟩ := h
    change iota (difference d) = m • iota lam at hd
    have hker : difference d - m • lam ∈ iota.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, hd, sub_self]
    rw [ambientPull_monomial, ambientPull_monomial, htu _ hker]
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul _ _ _ ha => rw [map_smul, map_smul, ha]

end Cutting.Hypertoric

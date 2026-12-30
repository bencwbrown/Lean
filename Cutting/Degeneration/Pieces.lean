module

public import Cutting.Degeneration.Fibres
public import Cutting.Degeneration.Cone
public import Cutting.Hypertoric.PolynomialBasis
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Flatness of the weight pieces in Theorem 2.1

The definition of a piece allows *all* monomials in z,w,q,y,s of the required
weight and degree. We show that the normal forms span this image and are
independent in the quotient. The coefficient ring may itself contain τ.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open MvPolynomial Cutting.Hypertoric

variable {ι R : Type} [CommRing R] [Fintype ι] {n r : ℕ}

abbrev Coeff (R : Type) [CommRing R] (n : ℕ) := MvPolynomial (Fin (n + 1)) R

/-- Exponents in the order q, y, s₂, …, sₙ. -/
def exps (k : Fin (n + 1) → ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm k

@[simp] theorem exps_apply (k : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    exps k j = k j := rfl

variable (F : ι → Coeff R n)

/-- One of the proposed standard monomials, as an actual quotient element. -/
def word (β : ι → ℤ) (k : Fin (n + 1) → ℕ) : PairRing F :=
  monomial (exps k) (1 : R) • p F β

/-- Arbitrary products in z,w, with a monomial in q,y,s as coefficient. -/
def raw (m : (ι ⊕ ι) →₀ ℕ) (k : Fin (n + 1) →₀ ℕ) : PairRing F :=
  Ideal.Quotient.mk (relations F) (monomial m (monomial k (1 : R)))

/-- The image of the original weight piece of total cut degree D. -/
def piece (β : ι → ℤ) (D : ℕ) : Submodule R (PairRing F) :=
  Submodule.span R {v | ∃ m k, difference m = β ∧ rotationDegree m + k.degree = D ∧
    raw F m k = v}

def standard (β : ι → ℤ) (D : ℕ) (k : BasisIndex n (slack β) D) : PairRing F :=
  word F β k.val

/-- Tower basis before any degree restriction. -/
def allBasis : Module.Basis ((Fin (n+1) →₀ ℕ) × (ι → ℤ)) R (PairRing F) :=
  (basisMonomials (Fin (n+1)) R).smulTower (pairBasis F)

theorem allBasis_apply (k : Fin (n+1) →₀ ℕ) (β : ι → ℤ) :
    allBasis F (k, β) = monomial k (1 : R) • p F β := by
  rw [allBasis, Module.Basis.smulTower_apply, coe_basisMonomials, pairBasis_apply]

theorem pair_flat : Module.Flat R (PairRing F) := by
  let _ := Module.Free.of_basis (allBasis F)
  infer_instance

theorem independent_standard (β : ι → ℤ) (D : ℕ) :
    LinearIndependent R (standard F β D) := by
  let f : BasisIndex n (slack β) D → (Fin (n+1) →₀ ℕ) × (ι → ℤ) :=
    fun k => (exps k.val, β)
  have hf : Function.Injective f := by
    intro k l h
    exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective (congrArg Prod.fst h))
  have eq : standard F β D = allBasis F ∘ f := by
    funext k
    exact (allBasis_apply F _ _).symm
  rw [eq]
  exact (allBasis F).linearIndependent.comp f hf

theorem standard_mem (β : ι → ℤ) (D : ℕ) (k : BasisIndex n (slack β) D) :
    standard F β D k ∈ piece F β D := by
  apply Submodule.subset_span
  refine ⟨minimalExp β, exps k.val, difference_minimalExp _, ?_, ?_⟩
  · rw [Finsupp.degree_eq_sum]
    exact k.property
  · simp [raw, mk_monomial, standard, word]

/-- A homogeneous coefficient of the right degree splits into basis terms. -/
theorem homogeneous_mem (β : ι → ℤ) (D e : ℕ) (he : slack β + e = D)
    (a : Coeff R n) (ha : a.IsHomogeneous e) :
    a • p F β ∈ Submodule.span R (Set.range (standard F β D)) := by
  rw [a.as_sum, Finset.sum_smul]
  refine Submodule.sum_mem _ fun k hk => ?_
  have hdeg : k.degree = e := by
    by_contra h
    exact (mem_support_iff.mp hk) (ha.coeff_eq_zero h)
  let b : BasisIndex n (slack β) D :=
    ⟨Finsupp.equivFunOnFinite k, by rw [← he, ← hdeg, Finsupp.degree_eq_sum]; rfl⟩
  have eq : monomial k (a.coeff k) • p F β = a.coeff k • standard F β D b := by
    change _ = a.coeff k • (monomial (Finsupp.equivFunOnFinite.symm
      (Finsupp.equivFunOnFinite k)) (1 : R) • p F β)
    rw [Equiv.symm_apply_apply, ← smul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))

theorem piece_eq_span (hF : ∀ i, (F i).IsHomogeneous 1) (β : ι → ℤ) (D : ℕ) :
    piece F β D = Submodule.span R (Set.range (standard F β D)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, k, hm, hd, rfl⟩
    rw [raw, mk_monomial, hm]
    refine homogeneous_mem F β D (k.degree + ∑ i, commonExp m i) ?_ _ ?_
    · have h := rotationDegree_normal β (commonExp m)
      rw [recover_exponents hm, Finsupp.degree_eq_sum] at h
      omega
    · apply (isHomogeneous_monomial (1 : R) rfl).mul
      exact IsHomogeneous.prod _ _ _ fun i _ => by simpa using (hF i).pow (commonExp m i)
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact standard_mem F β D k

/-- The requested basis of the image, indexed independently of the parameter. -/
def pieceBasis (hF : ∀ i, (F i).IsHomogeneous 1) (β : ι → ℤ) (D : ℕ) :
    Module.Basis (BasisIndex n (slack β) D) R (piece F β D) :=
  (Module.Basis.span (independent_standard F β D)).map
    (LinearEquiv.ofEq _ _ (piece_eq_span F hF β D).symm)

theorem pieceBasis_apply (hF : ∀ i, (F i).IsHomogeneous 1) (β : ι → ℤ) (D : ℕ)
    (k : BasisIndex n (slack β) D) :
    (pieceBasis F hF β D k).val = standard F β D k := by
  rw [pieceBasis, Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

theorem piece_flat (hF : ∀ i, (F i).IsHomogeneous 1) (β : ι → ℤ) (D : ℕ) :
    Module.Flat R (piece F β D) := by
  let _ := Module.Free.of_basis (pieceBasis F hF β D)
  infer_instance

theorem piece_rank [Nontrivial R] (hF : ∀ i, (F i).IsHomogeneous 1)
    (β : ι → ℤ) (D : ℕ) : Module.finrank R (piece F β D) =
      if slack β ≤ D then (D - slack β + n).choose n else 0 := by
  rw [Module.finrank_eq_nat_card_basis (pieceBasis F hF β D), card_basisIndex]

omit [Fintype ι] in
theorem axis_linear (A : ι → Fin r → R) (t : R) (i : ι) :
    (axis A t i).IsHomogeneous 1 := by
  unfold axis
  apply (isHomogeneous_X R 0).add
  apply IsHomogeneous.C_mul
  exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _

end Cutting.Degeneration

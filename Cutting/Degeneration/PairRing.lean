module

public import Cutting.Hypertoric.WeightSpace
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Normal forms for a family of pair relations

Over any commutative coefficient ring, including rings with zero divisors,
the relations $z_i w_i = F_i$ leave one free generator in each difference
degree. The proof constructs the inverse map by extracting the common powers
of each pair. It does not require any $F_i$ to be invertible or nonzero.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric MvPolynomial

variable {ι R : Type} [CommRing R]

/-- The pair equations, with arbitrary coefficients in the base ring. -/
def relations (F : ι → R) : Ideal (MvPolynomial (ι ⊕ ι) R) :=
  Ideal.span (Set.range fun i : ι => X (Sum.inl i) * X (Sum.inr i) - C (F i))

/-- Coordinate ring before taking semi-invariants. -/
abbrev PairRing (F : ι → R) := MvPolynomial (ι ⊕ ι) R ⧸ relations F

variable [Fintype ι]

/-- The class of the minimal monomial with prescribed exponent differences. -/
def p (F : ι → R) (β : ι → ℤ) : PairRing F :=
  Ideal.Quotient.mk _ (monomial (minimalExp β) 1)

variable (F : ι → R)

omit [Fintype ι] in
/-- Multiplication by one matched pair can be absorbed into the coefficient ring. -/
theorem mk_pair (i : ι) :
    Ideal.Quotient.mk (relations F) (X (.inl i) * X (.inr i)) =
      Ideal.Quotient.mk (relations F) (C (F i)) := by
  rw [← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

private theorem prod_single (i : ι) (n : ℕ) :
    (∏ j, F j ^ Finsupp.single i n j) = F i ^ n := by
  rw [Finset.prod_eq_single i]
  · rw [Finsupp.single_eq_same]
  · intro j _ hji
    rw [Finsupp.single_eq_of_ne hji, pow_zero]
  · simp

private theorem diagonal_single (i : ι) (n : ℕ) :
    monomial (diagonalExp (Finsupp.single i n)) (1 : R) =
      (X (.inl i) * X (.inr i)) ^ n := by
  classical
  have he : diagonalExp (Finsupp.single i n) =
      Finsupp.single (.inl i) n + Finsupp.single (.inr i) n := by
    ext (j | j) <;> simp [Finsupp.single_apply]
  rw [he, mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

/-- The class of a monomial in the matched pairs. -/
theorem mk_diagonal (s : ι →₀ ℕ) :
    Ideal.Quotient.mk (relations F) (monomial (diagonalExp s) 1) =
      Ideal.Quotient.mk (relations F) (C (∏ i, F i ^ s i)) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    have h : monomial (diagonalExp (u + v)) (1 : R) =
        monomial (diagonalExp u) 1 * monomial (diagonalExp v) 1 := by
      rw [map_add, monomial_mul_monomial, mul_one]
    rw [h, map_mul, hu, hv]
    simp only [add_apply, pow_add, Finset.prod_mul_distrib, map_mul]
  | single i n =>
    rw [diagonal_single, map_pow, mk_pair, prod_single, map_pow, map_pow]

/-- Reduce a general monomial, keeping track of its scalar coefficient. -/
theorem mk_monomial (m : (ι ⊕ ι) →₀ ℕ) (a : R) :
    Ideal.Quotient.mk (relations F) (monomial m a) =
      (a * ∏ i, F i ^ commonExp m i) • p F (difference m) := by
  have h : monomial m a =
      C a * (monomial (diagonalExp (commonExp m)) 1 * monomial (minimalExp (difference m)) 1) := by
    rw [monomial_mul_monomial, add_comm, recover_exponents (ℓ := difference m) rfl,
      C_mul_monomial, mul_one, mul_one]
  rw [h, ← mul_assoc, map_mul, map_mul, mk_diagonal, ← map_mul, ← map_mul,
    ← map_mul C, ← smul_eq_C_mul, p]
  exact map_smul (Ideal.Quotient.mkₐ R (relations F)) _ _

/-- Structure constants in the basis of minimal monomials. -/
theorem p_mul_p (β γ : ι → ℤ) :
    p F β * p F γ =
      (∏ i, F i ^ commonExp (minimalExp β + minimalExp γ) i) • p F (β + γ) := by
  unfold p
  rw [← map_mul, monomial_mul_monomial, mk_monomial, difference_add,
    difference_minimalExp, difference_minimalExp, mul_one, one_mul]
  rfl

/-- Collect the coefficients by difference degree before taking the quotient. -/
def collect : MvPolynomial (ι ⊕ ι) R →ₗ[R] ((ι → ℤ) →₀ R) :=
  (basisMonomials (ι ⊕ ι) R).constr R fun m =>
    Finsupp.single (difference m) (∏ i, F i ^ commonExp m i)

theorem collect_monomial (m : (ι ⊕ ι) →₀ ℕ) (a : R) :
    collect F (monomial m a) =
      Finsupp.single (difference m) (a * ∏ i, F i ^ commonExp m i) := by
  have h : monomial m a = a • basisMonomials (ι ⊕ ι) R m := by
    simp [coe_basisMonomials, smul_monomial]
  rw [h, map_smul, collect, Module.Basis.constr_basis, Finsupp.smul_single, smul_eq_mul]

/-- Reduction gives the same answer on a product by a pair as on a product
by its prescribed coefficient, even with an arbitrary polynomial multiplier. -/
theorem collect_mul_pair (i : ι) (f : MvPolynomial (ι ⊕ ι) R) :
    collect F (X (.inl i) * X (.inr i) * f) = collect F (C (F i) * f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [mul_add, mul_add, map_add, map_add, hf, hg]
  | monomial m a =>
    have h := diagonal_single (R := R) i 1
    rw [pow_one] at h
    rw [← h, monomial_mul_monomial, C_mul_monomial, collect_monomial, collect_monomial,
      difference_add, difference_diagonalExp, zero_add, commonExp_add, one_mul]
    simp only [add_apply, pow_add, Finset.prod_mul_distrib, prod_single, pow_one]
    rw [← mul_assoc, mul_comm a]

theorem collect_vanishes {f : MvPolynomial (ι ⊕ ι) R} (hf : f ∈ relations F) :
    collect F f = 0 := by
  unfold relations Ideal.span at hf
  induction hf using Submodule.closure_induction with
  | zero => exact map_zero _
  | add f g _ _ hf hg => rw [map_add, hf, hg, zero_add]
  | smul_mem r f hf =>
    obtain ⟨i, rfl⟩ := hf
    rw [smul_eq_mul, mul_comm, sub_mul, map_sub, collect_mul_pair, sub_self]

/-- The coefficient extraction map on the quotient. -/
def pairCoordinates : PairRing F →ₗ[R] ((ι → ℤ) →₀ R) :=
  ((relations F).restrictScalars R).liftQ (collect F) (by
    intro f hf
    exact collect_vanishes F hf)

@[simp] theorem pairCoordinates_p (β : ι → ℤ) :
    pairCoordinates F (p F β) = Finsupp.single β 1 := by
  change collect F (monomial (minimalExp β) 1) = _
  simp [collect_monomial]

/-- The minimal monomials are independent even after imposing all the relations. -/
theorem linearIndependent_p : LinearIndependent R (p F) := by
  apply LinearIndependent.of_comp (pairCoordinates F)
  have h : (pairCoordinates F) ∘ (p F) = fun β => Finsupp.single β 1 :=
    funext (pairCoordinates_p F)
  rw [h]
  exact Finsupp.linearIndependent_single_one R _

theorem span_p : Submodule.span R (Set.range (p F)) = ⊤ := by
  apply top_unique
  intro f hf
  clear hf
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
  induction g using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [mk_monomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  | add g h hg hh =>
    rw [map_add]
    exact Submodule.add_mem _ hg hh

/-- An explicit basis over the coefficient ring, indexed by all exponent differences. -/
def pairBasis : Module.Basis (ι → ℤ) R (PairRing F) :=
  Module.Basis.mk (linearIndependent_p F) (span_p F).ge

@[simp] theorem pairBasis_apply (β : ι → ℤ) : pairBasis F β = p F β :=
  Module.Basis.mk_apply _ _ _

/-- Unique finite linear combinations of minimal monomials. -/
def pairEquiv : PairRing F ≃ₗ[R] ((ι → ℤ) →₀ R) :=
  (pairBasis F).repr

@[simp] theorem pairEquiv_p (β : ι → ℤ) :
    pairEquiv F (p F β) = Finsupp.single β 1 := by
  rw [pairEquiv, ← pairBasis_apply, Module.Basis.repr_self]

end Cutting.Degeneration

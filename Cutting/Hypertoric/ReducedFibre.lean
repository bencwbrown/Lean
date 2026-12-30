module

public import Cutting.Hypertoric.MomentReduction
public import Cutting.Hypertoric.LinearQuotient
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The ideal of the zero fibre

In Proposition 5.1 of Part II, we need the equations in the products
hᵢ = zᵢ wᵢ to generate the full vanishing ideal. If B₀/J is a domain and each
hᵢ survives, the quotient P/JP embeds in the Laurent polynomial ring (B₀/J)[ℤ^ι] by
substituting wᵢ = hᵢ/zᵢ. We prove injectivity by computing each Laurent
coefficient, then use the Nullstellensatz for the statement on points.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial
open scoped Classical

variable {ι K ρ : Type*} [Field K] [Fintype ι]

/-- A polynomial is the sum of its finitely many weight components. -/
theorem sum_insert_extract (p : MvPolynomial (ι ⊕ ι) K) :
    ∑ ℓ ∈ p.support.image difference, insertWeight K ℓ (extractWeight K ℓ p) = p := by
  calc
    _ = ∑ ℓ ∈ p.support.image difference, ∑ m ∈ p.support,
        insertWeight K ℓ (extractWeight K ℓ (monomial m (p.coeff m))) := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← map_sum, ← map_sum, support_sum_monomial_coeff]
    _ = ∑ m ∈ p.support, monomial m (p.coeff m) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_eq_single_of_mem (difference m) (Finset.mem_image_of_mem difference hm)]
      · simp [extractWeight_monomial, recover_exponents (show difference m = difference m from rfl)]
      · intro ℓ _ hℓ
        simp [extractWeight_monomial, Ne.symm hℓ]
    _ = p := support_sum_monomial_coeff _

/-- Membership in JP can be checked one coefficient in B₀ at a time. -/
theorem mem_extendedIdeal_iff (J : Ideal (MvPolynomial ι K)) (p : MvPolynomial (ι ⊕ ι) K) :
    p ∈ extendedIdeal J ↔ ∀ ℓ, extractWeight K ℓ p ∈ J := by
  constructor
  · exact fun h ℓ => extract_mem_ideal J ℓ h
  · intro h
    rw [← sum_insert_extract p]
    exact (extendedIdeal J).sum_mem fun ℓ _ => (insert_mem_extendedIdeal_iff J ℓ _).mpr (h ℓ)

section Laurent

variable (J : Ideal (MvPolynomial ι K))

/-- The powers of h contributed by the w variables in the substitution. -/
private def rightExp : ((ι ⊕ ι) →₀ ℕ) →+ (ι →₀ ℕ) where
  toFun m := Finsupp.equivFunOnFinite.symm fun i => m (.inr i)
  map_zero' := by ext; rfl
  map_add' := by intros; ext; rfl

private def laurentMonomial : Multiplicative ((ι ⊕ ι) →₀ ℕ) →*
    AddMonoidAlgebra (MvPolynomial ι K ⧸ J) (ι → ℤ) where
  toFun m := AddMonoidAlgebra.single (difference m.toAdd)
    (Ideal.Quotient.mk J (monomial (rightExp m.toAdd) 1))
  map_one' := by
    have hd : difference (0 : (ι ⊕ ι) →₀ ℕ) = 0 := by funext i; simp [difference]
    rw [toAdd_one, hd, map_zero, ← MvPolynomial.one_def, map_one]
    rfl
  map_mul' a b := by
    rw [toAdd_mul, difference_add, map_add, AddMonoidAlgebra.single_mul_single,
      ← map_mul, monomial_mul_monomial, one_mul]

private def laurentMap : MvPolynomial (ι ⊕ ι) K →ₐ[K]
    AddMonoidAlgebra (MvPolynomial ι K ⧸ J) (ι → ℤ) :=
  AddMonoidAlgebra.lift K _ _ (laurentMonomial J)

private theorem laurentMap_monomial (m : (ι ⊕ ι) →₀ ℕ) (a : K) :
    laurentMap J (monomial m a) = AddMonoidAlgebra.single (difference m)
      (Ideal.Quotient.mk J (monomial (rightExp m) a)) := by
  change laurentMap J (AddMonoidAlgebra.single m a) = _
  rw [laurentMap, AddMonoidAlgebra.lift_single]
  change a • AddMonoidAlgebra.single (difference m)
    (Ideal.Quotient.mkₐ K J (monomial (rightExp m) 1)) = _
  rw [AddMonoidAlgebra.smul_single, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rfl

/-- The coefficient at ℓ differs from the extracted polynomial by the
h-monomial contributed by the negative entries of ℓ. -/
private theorem laurentMap_coeff (p : MvPolynomial (ι ⊕ ι) K) (ℓ : ι → ℤ) :
    (laurentMap J p).coeff ℓ =
      Ideal.Quotient.mk J (monomial (rightExp (minimalExp ℓ)) 1) *
        Ideal.Quotient.mk J (extractWeight K ℓ p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq, map_add, map_add, mul_add]
  | monomial m a =>
    rw [laurentMap_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      extractWeight_monomial]
    by_cases he : difference m = ℓ
    · have hr := congrArg rightExp (recover_exponents he)
      rw [map_add, show rightExp (diagonalExp (commonExp m)) = commonExp m by ext; rfl] at hr
      rw [ite_eq_left he, ite_eq_left he.symm, ← map_mul, monomial_mul_monomial, one_mul, hr]
    · simp [he, Ne.symm he]

omit [Fintype ι] in
private theorem monomial_survives [J.IsPrime] (hx : ∀ i, X i ∉ J) (s : ι →₀ ℕ) :
    Ideal.Quotient.mk J (monomial s 1) ≠ 0 := by
  rw [monic_monomial_eq, Finsupp.prod, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  rw [map_pow]
  exact pow_ne_zero _ fun hi => hx i (Ideal.Quotient.eq_zero_iff_mem.mp hi)

private theorem laurentMap_eq_zero_iff [J.IsPrime] (hx : ∀ i, X i ∉ J)
    (p : MvPolynomial (ι ⊕ ι) K) : laurentMap J p = 0 ↔ p ∈ extendedIdeal J := by
  rw [mem_extendedIdeal_iff]
  constructor
  · intro hp ℓ
    have h : (laurentMap J p).coeff ℓ = 0 := by rw [hp]; rfl
    rw [laurentMap_coeff] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((mul_eq_zero.mp h).resolve_left (monomial_survives J hx _))
  · intro h
    apply AddMonoidAlgebra.ext
    ext ℓ
    rw [laurentMap_coeff, Ideal.Quotient.eq_zero_iff_mem.mpr (h ℓ), mul_zero]
    rfl

/-- If B₀/J is a domain and no coordinate hᵢ vanishes identically, P/JP
is a domain as well. -/
theorem extendedIdeal_isPrime [J.IsPrime] (hx : ∀ i, X i ∉ J) :
    (extendedIdeal J).IsPrime := by
  have hker : extendedIdeal J = RingHom.ker (laurentMap J).toRingHom :=
    Ideal.ext fun p => (laurentMap_eq_zero_iff J hx p).symm
  rw [hker]
  exact RingHom.ker_isPrime _

end Laurent

/-- Taking points of the extension amounts to substituting zᵢ wᵢ for hᵢ. -/
theorem mem_zeroLocus_extendedIdeal_iff (J : Ideal (MvPolynomial ι K)) (x : ι ⊕ ι → K) :
    x ∈ zeroLocus K (extendedIdeal J) ↔
      (fun i => x (.inl i) * x (.inr i)) ∈ zeroLocus K J := by
  have he : (aeval x).comp (hMap K) = aeval (fun i => x (.inl i) * x (.inr i)) := by
    ext i
    simp
  change J.map (hMap K).toRingHom ≤ RingHom.ker (aeval x).toRingHom ↔ _
  rw [Ideal.map_le_iff_le_comap]
  change (∀ p ∈ J, ((aeval x).comp (hMap K)) p = 0) ↔ _
  rw [he, mem_zeroLocus_iff]

omit [Fintype ι] in
/-- The zero set in the h-coordinates is the kernel of the moment matrix. -/
theorem mem_zeroLocus_momentIdeal_iff (g : ρ → ι →₀ K) (v : ι → K) :
    v ∈ zeroLocus K (momentIdeal g) ↔ momentLinearMap g v = 0 := by
  rw [momentIdeal, zeroLocus_span, Set.mem_ofPred_eq, Set.forall_mem_range, funext_iff]
  simp [linearForm, momentLinearMap_apply, Finsupp.linearCombination_apply, Finsupp.sum]

omit [Fintype ι] in
/-- A kernel vector with nonzero i-th entry witnesses that hᵢ survives. -/
theorem X_notMem_momentIdeal (g : ρ → ι →₀ K) (i : ι)
    (h : ∃ v, momentLinearMap g v = 0 ∧ v i ≠ 0) : X i ∉ momentIdeal g := by
  obtain ⟨v, hv, hi⟩ := h
  intro hx
  have hz := (mem_zeroLocus_momentIdeal_iff g v).mpr hv
  exact hi (by simpa using mem_zeroLocus_iff.mp hz (X i) hx)

omit [Fintype ι] in
/-- In §2.1 the images of the basis vectors under the inclusion give
relations among the normals uᵢ. Evaluating the normals against a covector that
detects uᵢ produces a point of the linear zero locus with hᵢ ≠ 0. -/
theorem X_notMem_momentIdeal_of_normals {V : Type*} [AddCommGroup V] [Module K V]
    {g : ρ → ι →₀ K} (u : ι → V) (hrel : ∀ j, Finsupp.linearCombination K u (g j) = 0)
    (hu : ∀ i, u i ≠ 0) (i : ι) : X i ∉ momentIdeal g := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K (hu i)
  apply X_notMem_momentIdeal
  refine ⟨φ ∘ u, ?_, hφ⟩
  funext j
  rw [momentLinearMap_apply, ← Finsupp.apply_linearCombination, hrel, map_zero]
  rfl

/-- The equations for the zero fibre in the original coordinates. -/
theorem zeroLocus_extended_momentIdeal (g : ρ → ι →₀ K) :
    zeroLocus K (extendedIdeal (momentIdeal g)) =
      {x : ι ⊕ ι → K | momentLinearMap g (fun i => x (.inl i) * x (.inr i)) = 0} := by
  ext x
  rw [mem_zeroLocus_extendedIdeal_iff, mem_zeroLocus_momentIdeal_iff, Set.mem_ofPred_eq]

variable [Fintype ρ] {n : ℕ} {g : ρ → ι →₀ K}

/-- The linear ideal is prime since its quotient is a polynomial ring. -/
theorem momentIdeal_isPrime (hg : LinearIndependent K g)
    (hdim : Fintype.card ι = Fintype.card ρ + n) : (momentIdeal g).IsPrime := by
  have hker : momentIdeal g = RingHom.ker (momentProjection hg hdim).toRingHom :=
    Ideal.ext fun p => (momentProjection_eq_zero_iff hg hdim p).symm
  rw [hker]
  exact RingHom.ker_isPrime _

/-- The scheme defined by the moment equations is integral if every
coordinate hᵢ survives in the linear quotient. -/
theorem extended_momentIdeal_isPrime (hg : LinearIndependent K g)
    (hdim : Fintype.card ι = Fintype.card ρ + n) (hx : ∀ i, X i ∉ momentIdeal g) :
    (extendedIdeal (momentIdeal g)).IsPrime := by
  have := momentIdeal_isPrime hg hdim
  exact extendedIdeal_isPrime _ hx

/-- Part II, Proposition 5.1. The extended ideal consists of exactly the
polynomials vanishing on the moment zero fibre over an algebraically closed field. -/
theorem moment_vanishingIdeal [IsAlgClosed K] (hg : LinearIndependent K g)
    (hdim : Fintype.card ι = Fintype.card ρ + n) (hx : ∀ i, X i ∉ momentIdeal g) :
    vanishingIdeal K
      {x : ι ⊕ ι → K | momentLinearMap g (fun i => x (.inl i) * x (.inr i)) = 0} =
        extendedIdeal (momentIdeal g) := by
  rw [← zeroLocus_extended_momentIdeal, vanishingIdeal_zeroLocus_eq_radical,
    (extended_momentIdeal_isPrime hg hdim hx).radical]

end Cutting.Hypertoric

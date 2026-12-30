module

public import Cutting.Hypertoric.Multiplicity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Fintype.Vector
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The filtered polynomial space in Part II, §6.1

After factoring out the minimal monomial of degree S, the remaining
polynomial has at most d − S degrees to spend. Homogenising with y
recovers precisely the indices in (39), even when the space is zero.
-/

@[expose] public section

noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial

/-- The shift S is included in the bound so that the space vanishes for d < S. -/
def degreePiece (K ι : Type*) [Field K] (S d : ℕ) : Submodule K (MvPolynomial ι K) :=
  restrictSupport K {k : ι →₀ ℕ | S + k.degree ≤ d}

theorem degreePiece_eq_span (K ι : Type*) [Field K] (S d : ℕ) :
    degreePiece K ι S d =
      Submodule.span K ((fun k => monomial k (1 : K)) '' {k : ι →₀ ℕ | S + k.degree ≤ d}) :=
  restrictSupport_eq_span K _

theorem mem_degreePiece_iff {K ι : Type*} [Field K] {S d : ℕ} {p : MvPolynomial ι K} :
    p ∈ degreePiece K ι S d ↔ ∀ k ∈ p.support, S + k.degree ≤ d := by
  rw [degreePiece, mem_restrictSupport_iff]
  exact ⟨fun h k hk => h hk, fun h k hk => h k hk⟩

/-- The zero polynomial belongs at every level, including levels below S. -/
theorem mem_degreePiece_iff_totalDegree {K ι : Type*} [Field K] {S d : ℕ}
    {p : MvPolynomial ι K} :
    p ∈ degreePiece K ι S d ↔ p = 0 ∨ S + p.totalDegree ≤ d := by
  constructor
  · intro h
    by_cases hp : p = 0
    · exact Or.inl hp
    right
    obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hp)
      (fun k => k.sum fun _ e => e)
    rw [totalDegree, heq]
    exact mem_degreePiece_iff.mp h k hk
  · rintro (rfl | h)
    · exact Submodule.zero_mem _
    · exact mem_degreePiece_iff.mpr fun _ hk => (Nat.add_le_add_left (le_totalDegree hk) S).trans h

section Substitution

variable {K ι κ : Type*} [Field K]

theorem map_degreePiece_le (F : MvPolynomial ι K →ₐ[K] MvPolynomial κ K)
    (hF : ∀ p, (F p).totalDegree ≤ p.totalDegree) (S d : ℕ) :
    (degreePiece K ι S d).map F.toLinearMap ≤ degreePiece K κ S d := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hq
  apply mem_degreePiece_iff_totalDegree.mpr
  rcases mem_degreePiece_iff_totalDegree.mp hp with rfl | h
  · exact Or.inl (map_zero F)
  · exact Or.inr ((Nat.add_le_add_left (hF p) S).trans h)

/-- If projection and choice of representatives both preserve the degree
bound, the projection takes the filtered piece onto the entire filtered target. -/
theorem map_degreePiece_eq (F : MvPolynomial ι K →ₐ[K] MvPolynomial κ K)
    (G : MvPolynomial κ K →ₐ[K] MvPolynomial ι K)
    (hF : ∀ p, (F p).totalDegree ≤ p.totalDegree)
    (hG : ∀ p, (G p).totalDegree ≤ p.totalDegree)
    (hFG : ∀ p, F (G p) = p) (S d : ℕ) :
    (degreePiece K ι S d).map F.toLinearMap = degreePiece K κ S d := by
  refine le_antisymm (map_degreePiece_le F hF S d) ?_
  intro p hp
  exact Submodule.mem_map.mpr ⟨G p, map_degreePiece_le G hG S d
    (Submodule.mem_map_of_mem hp), hFG p⟩

end Substitution

/-- The slot 0 records the exponent of y. Evaluation at y = 1 forgets it.
Conversely, the remaining degree d − S − |k| determines that exponent. -/
def dropY (n S d : ℕ) :
    BasisIndex n S d ≃ {k : Fin n →₀ ℕ // S + k.degree ≤ d} where
  toFun t := ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin n => t.val i.succ), by
    have ht := t.property
    rw [Fin.sum_univ_succ] at ht
    rw [Finsupp.degree_eq_sum, Finsupp.coe_equivFunOnFinite_symm]
    omega⟩
  invFun k := ⟨Fin.cons (d - (S + k.val.degree)) (fun i => k.val i), by
    have hk := k.property
    rw [Fin.sum_cons, ← Finsupp.degree_eq_sum]
    omega⟩
  left_inv t := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht := t.property
      rw [Fin.sum_univ_succ] at ht
      simp only [Fin.cons_zero, Finsupp.degree_eq_sum, Finsupp.coe_equivFunOnFinite_symm]
      omega
    · simp
  right_inv k := by
    apply Subtype.ext
    ext i
    simp

instance finiteBasisIndex (n S d : ℕ) : Finite (BasisIndex n S d) := by
  by_cases h : S ≤ d
  · exact Finite.of_equiv _ (basisIndexEquiv n h).symm
  · let _ := no_basisIndex n (Nat.lt_of_not_ge h)
    infer_instance

/-- Apply the cutoff after the moment equations have left n independent variables. -/
abbrev filteredPiece (K : Type*) [Field K] (n S d : ℕ) :=
  degreePiece K (Fin n) S d

/-- The monomial basis, indexed by the n exponents together with the power of y. -/
def filteredPieceBasis (K : Type*) [Field K] (n S d : ℕ) :
    Module.Basis (BasisIndex n S d) K (filteredPiece K n S d) :=
  (basisRestrictSupport K {k : Fin n →₀ ℕ | S + k.degree ≤ d}).reindex (dropY n S d).symm

theorem filteredPieceBasis_apply (K : Type*) [Field K] {n S d : ℕ} (t : BasisIndex n S d) :
    (filteredPieceBasis K n S d t : MvPolynomial (Fin n) K) =
      monomial (dropY n S d t).val 1 := by
  change ((basisRestrictSupport K {k : Fin n →₀ ℕ | S + k.degree ≤ d}).reindex
    (dropY n S d).symm t).val = _
  rw [Module.Basis.reindex_apply]
  exact congrArg (fun v : (Fin n →₀ ℕ) →₀ K => AddMonoidAlgebra.ofCoeff v)
    (Finsupp.supportedEquivFinsupp_symm_single (R := K)
      {k : Fin n →₀ ℕ | S + k.degree ≤ d} (dropY n S d t) (1 : K))

instance finiteDimensional_filteredPiece (K : Type*) [Field K] (n S d : ℕ) :
    FiniteDimensional K (filteredPiece K n S d) :=
  Module.Finite.of_basis (filteredPieceBasis K n S d)

/-- The dimension calculation in Theorem 6.1 for the filtered polynomial model. -/
theorem finrank_filteredPiece (K : Type*) [Field K] (n S d : ℕ) :
    Module.finrank K (filteredPiece K n S d) =
      if S ≤ d then (d - S + n).choose n else 0 := by
  rw [Module.finrank_eq_nat_card_basis (filteredPieceBasis K n S d), card_basisIndex]

end Cutting.Hypertoric

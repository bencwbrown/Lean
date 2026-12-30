module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.NatCard
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting the indices in Part II, equation (39)

Once a basis has the form pₓ q₁ᵏ¹ ⋯ qₙᵏⁿ yᶜ, only the exponents remain to be
counted. Here n counts the independent generators *after* the quotient.
`PolynomialBasis` constructs the basis, and `FilteredQuotient` transports it
to the filtered subspace in the quotient of the original polynomial ring.
-/

@[expose] public section

namespace Cutting.Hypertoric

/-- The extra slot is for y. Writing the constraint additively rules out
spurious solutions when the minimum degree S exceeds d. -/
def BasisIndex (n S d : ℕ) := {k : Fin (n + 1) → ℕ // S + (∑ i, k i) = d}

/-- Distribute the remaining degree among n + 1 slots by recording a
multiset of slots, with repetition giving each exponent. -/
noncomputable def basisIndexEquiv (n : ℕ) {S d : ℕ} (h : S ≤ d) :
    BasisIndex n S d ≃ Sym (Fin (n + 1)) (d - S) := by
  refine Equiv.trans ?_ (Sym.equivNatSumOfFintype (Fin (n + 1)) (d - S)).symm
  exact Equiv.subtypeEquivRight fun k => by omega

theorem no_basisIndex (n : ℕ) {S d : ℕ} (h : d < S) : IsEmpty (BasisIndex n S d) := by
  constructor
  rintro ⟨k, hk⟩
  omega

/-- The counting step of Theorem 6.1, including d < S and d = S. -/
theorem card_basisIndex (n S d : ℕ) :
    Nat.card (BasisIndex n S d) = if S ≤ d then (d - S + n).choose n else 0 := by
  split
  · next h =>
    rw [Nat.card_congr (basisIndexEquiv n h), Sym.natCard_sym_eq_choose, Nat.card_fin,
      show n + 1 + (d - S) - 1 = d - S + n by omega, Nat.choose_symm_add]
  · next h =>
    let _ := no_basisIndex n (Nat.lt_of_not_ge h)
    exact Nat.card_of_isEmpty

end Cutting.Hypertoric

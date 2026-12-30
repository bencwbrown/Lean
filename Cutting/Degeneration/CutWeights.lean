module

public import Cutting.Degeneration.TaggedMoment
public import Cutting.Degeneration.CutCompact
public import Cutting.Degeneration.CentralEvaluation
public import Cutting.Degeneration.PairPoint

/-!
# The doubled coordinates and the extra character

The metric coordinates use the original w and U. The algebraic
coordinates use wᵢ/cᵢ and s, with U = (1-t)s. Only the metric
coordinates occur in the norm minimisation.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

abbrev Position (ι : Type) (n : ℕ) := (ι ⊕ ι) ⊕ Option (Fin n)
abbrev ArrayPoint (ι : Type) (n : ℕ) := Option (Position ι n) → ℂ

def physical (t : ℝ) (x : ArrayPoint ι n) : Ambient ι (Fin n) :=
  (t, fun i => x (some (.inl (.inl i))), fun i => x (some (.inl (.inr i))),
   fun j => x (some (.inr (some j))), x (some (.inr none)))

def tagged (b : ℂ) (p : Ambient ι (Fin n)) : ArrayPoint ι n
  | none => b
  | some (.inl (.inl i)) => p.2.1 i
  | some (.inl (.inr i)) => p.2.2.1 i
  | some (.inr (some j)) => p.2.2.2.1 j
  | some (.inr none) => p.2.2.2.2

omit [Fintype ι] in
theorem physical_tagged (t : ℝ) (b : ℂ) (p : Ambient ι (Fin n)) (h : p.1 = (t : ℂ)) :
    physical t (tagged b p) = p := by
  change ((t : ℂ),p.2) = p
  rw [← h]

omit [Fintype ι] in
theorem continuous_physical (t : ℝ) : Continuous (physical (ι := ι) (n := n) t) := by
  unfold physical
  fun_prop

omit [Fintype ι] in
theorem continuous_tagged (b : ℂ) : Continuous (tagged (ι := ι) (n := n) b) := by
  apply continuous_pi
  rintro (_|((i|i)|(_|j))) <;> simp only [tagged] <;> fun_prop

def rows (n : ℕ) (P : ι → ι → ℤ) (lam : ι → ℤ) (d : ℕ) :
    Option ι → Option (Position ι n) → ℤ
  | none, none => -(d : ℤ)
  | none, some (.inl (.inl _)) => 0
  | none, some (.inl (.inr _)) => 1
  | none, some (.inr _) => 1
  | some j, none => -∑ i, P j i * lam i
  | some j, some (.inl (.inl i)) => P j i
  | some j, some (.inl (.inr i)) => -P j i
  | some _, some (.inr _) => 0

variable {M : Type} [AddCommGroup M]

/-- The row equations for the compact group and the lattice of its
invariants, expressed using the same matrix. -/
structure CutWeights (P : ι → ι → ℤ) (D : M →+ (ι → ℤ)) (lam : ι → ℤ)
    (E : Set (ι → ℝ)) (K : Subgroup (ι → Circle)) : Prop where
  integral : ∀ v : ι → ℤ, (∀ j, ∑ i, P j i * v i = 0) ↔ ∃ a, v = D a
  real : ∀ v : ι → ℝ, (∀ j, ∑ i, (P j i : ℝ) * (v i - (lam i : ℝ)) = 0) ↔ v ∈ E
  phases : ∀ r : ι → Circle, (∃ u : ι → Circle, ∀ i, r i = ∏ j, u j ^ P j i) ↔ r ∈ K

variable {P : ι → ι → ℤ} {D : M →+ (ι → ℤ)} {lam : ι → ℤ}
  {E : Set (ι → ℝ)} {K : Subgroup (ι → Circle)}

theorem CutWeights.balanced (hw : CutWeights P D lam E K) (d : ℕ) (t : ℝ)
    (x : ArrayPoint ι n) :
    Balanced (rows n P lam d) x ↔ amount (physical t x) = d ∧ balance (physical t x) ∈ E := by
  rw [← hw.real]
  have h0 : (∑ i, (rows n P lam d none i : ℝ) * mass x i = 0) ↔
      amount (physical t x) = d := by
    simp only [Fintype.sum_option,Fintype.sum_sum_type, rows, mass, physical, amount, coordMoment,
      Int.cast_neg, Int.cast_zero, Int.cast_natCast, Int.cast_one, mul_one, zero_mul,
      one_mul, Finset.sum_const_zero]
    constructor <;> intro h <;> linarith
  have hj (j : ι) : (∑ i, (rows n P lam d (some j) i : ℝ) * mass x i = 0) ↔
      ∑ i, (P j i : ℝ) * (balance (physical t x) i - (lam i : ℝ)) = 0 := by
    simp only [Fintype.sum_option,Fintype.sum_sum_type, rows, mass, physical, balance, coordMoment,
      Int.cast_neg, Int.cast_sum, Int.cast_mul, Int.cast_zero, mul_one, zero_mul, Finset.sum_const_zero,
      mul_sub, neg_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  exact ⟨fun h => ⟨h0.mp (h none), fun j => (hj j).mp (h (some j))⟩,
    fun h j => by cases j with
      | none => exact h0.mpr h.1
      | some j => exact (hj j).mpr (h.2 j)⟩

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.Cone
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.Finsupp.PWO
import Cutting.Hypertoric.Rotation

/-!
# Finite generation before applying the moment relations

Keeping every exponent makes multiplication coordinatewise addition even
over the parameter line. For two comparable admissible monomials, their
quotient is still admissible. Hence Dickson's lemma supplies finitely many
generators before passage to the quotient by the moment relations.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric

/-- Tensor degree, the exponents of the original pairs, and the exponents
of all the polynomial variables including the axial variable. -/
abbrev RawLabel (ι : Type) (n : ℕ) := ℕ × ((ι ⊕ ι) →₀ ℕ) × (Fin (n + 1) →₀ ℕ)

variable {ι M : Type} [Fintype ι] [AddCommGroup M]

/-- The joint character conditions on the unreduced monomials. -/
def rawCone (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d n : ℕ) :
    AddSubmonoid (RawLabel ι n) where
  carrier := {a | ∃ x : M, difference a.2.1 = labelWeight L lam a.1 x ∧
    rotationDegree a.2.1 + a.2.2.degree = a.1 * d}
  zero_mem' := by
    refine ⟨0, ?_, ?_⟩
    · ext i
      simp [difference, labelWeight]
    · simp [rotationDegree]
  add_mem' := by
    rintro a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
    refine ⟨x + y, ?_, ?_⟩
    · rw [Prod.fst_add, Prod.snd_add, Prod.fst_add, difference_add, hx, hy,
        Nat.cast_add, labelWeight_add]
    · rw [Prod.snd_add, Prod.fst_add, Prod.snd_add, Prod.fst_add, rotationDegree_add,
        map_add, add_mul, ← ha, ← hb, add_add_add_comm]

variable (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d n : ℕ)

theorem mem_rawCone (a : RawLabel ι n) :
    a ∈ rawCone L lam d n ↔ ∃ x : M, difference a.2.1 = labelWeight L lam a.1 x ∧
      rotationDegree a.2.1 + a.2.2.degree = a.1 * d := Iff.rfl

/-- Cancellation subtracts the two witnesses in the residual lattice. -/
theorem mem_rawCone_of_add_mem {a b : RawLabel ι n}
    (ha : a ∈ rawCone L lam d n) (hab : a + b ∈ rawCone L lam d n) :
    b ∈ rawCone L lam d n := by
  obtain ⟨x, hx, hm⟩ := ha
  obtain ⟨y, hy, hn⟩ := hab
  refine ⟨y - x, ?_, ?_⟩
  · apply add_left_cancel (a := difference a.2.1)
    rw [Prod.snd_add, Prod.fst_add] at hy
    rw [← difference_add, hy, hx, ← labelWeight_add, add_sub_cancel, Prod.fst_add, Nat.cast_add]
  · rw [Prod.snd_add, Prod.fst_add, Prod.snd_add, Prod.fst_add, rotationDegree_add,
      map_add, add_mul, add_add_add_comm, hm] at hn
    exact add_left_cancel hn

/-- Dickson's argument for a submonoid closed under cancelling summands. -/
private theorem fg_of_add_cancel {A : Type} [AddCommMonoid A] [PartialOrder A]
    [CanonicallyOrderedAdd A] [IsOrderedCancelAddMonoid A] [WellQuasiOrderedLE A]
    (C : AddSubmonoid A) (hC : ∀ {x y}, x ∈ C → x + y ∈ C → y ∈ C) : C.FG := by
  let atoms := {x : A | x ∈ C ∧ x ≠ 0 ∧
    ¬ ∃ y z : A, y ∈ C ∧ z ∈ C ∧ y ≠ 0 ∧ z ≠ 0 ∧ y + z = x}
  have ha : IsAntichain (· ≤ ·) atoms := by
    intro x hx y hy hne h
    obtain ⟨z, rfl⟩ := le_iff_exists_add.mp h
    exact hy.2.2 ⟨x, z, hx.1, hC hx.1 hy.1, hx.2.1,
      fun hz => hne (by rw [hz, add_zero]), rfl⟩
  refine (AddSubmonoid.fg_iff C).mpr
    ⟨atoms, le_antisymm ?_ ?_, WellQuasiOrderedLE.finite_of_isAntichain ha⟩
  · exact AddSubmonoid.closure_le.mpr fun _ hx => hx.1
  · intro x
    induction x using (wellFounded_lt (α := A)).induction with
    | h x ih =>
      intro hx
      by_cases h0 : x = 0
      · exact h0 ▸ (AddSubmonoid.closure atoms).zero_mem
      by_cases h : ∃ y z : A, y ∈ C ∧ z ∈ C ∧ y ≠ 0 ∧ z ≠ 0 ∧ y + z = x
      · obtain ⟨y, z, hy, hz, hy0, hz0, rfl⟩ := h
        exact (AddSubmonoid.closure atoms).add_mem
          (ih y (lt_add_of_pos_right y (pos_of_ne_zero hz0)) hy)
          (ih z (lt_add_of_pos_left z (pos_of_ne_zero hy0)) hz)
      · exact AddSubmonoid.subset_closure ⟨hx, h0, h⟩

/-- The unreduced exponent monoid is finitely generated for every residual
lattice map. Only existence of a residual weight is required. -/
theorem rawCone_fg : (rawCone L lam d n).FG :=
  fg_of_add_cancel _ (mem_rawCone_of_add_mem L lam d n)

end Cutting.Degeneration

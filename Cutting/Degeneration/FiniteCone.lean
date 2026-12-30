module

public import Cutting.Degeneration.Cone
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.WellQuasiOrder

/-!
# Finite generation of the label cone

Use the values of all defining forms as coordinates. On the cone they are
nonnegative, and one label divides another exactly when its coordinates are
componentwise smaller or equal. Dickson's lemma makes the indecomposable
labels finite. The same order gives an induction proving that they generate.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

/-- An integral half-space presentation with trivial common kernel gives a
finitely generated monoid. The ambient group need not have a chosen basis. -/
theorem fg_of_halfspaces {G σ : Type} [AddCommGroup G] [Finite σ]
    (C : AddSubmonoid G) (f : σ → G →+ ℤ)
    (hC : ∀ x, x ∈ C ↔ ∀ i, 0 ≤ f i x) (hker : ∀ x, (∀ i, f i x = 0) → x = 0) :
    C.FG := by
  let v (x : G) (i : σ) := (f i x).toNat
  have hsub {x y : G} (hx : x ∈ C) (hy : y ∈ C) (h : v x ≤ v y) : y - x ∈ C := by
    apply (hC _).mpr
    intro i
    rw [map_sub]
    have hx' := (hC _).mp hx i
    have hy' := (hC _).mp hy i
    have hi : (f i x).toNat ≤ (f i y).toNat := h i
    omega
  have hlt {x y : G} (hx : x ∈ C) (hy : y ∈ C) (hne : y ≠ 0) : v x < v (x + y) := by
    refine lt_of_le_not_ge (fun i => Int.toNat_le_toNat ?_) ?_
    · rw [map_add]
      exact le_add_of_nonneg_right ((hC y).mp hy i)
    · intro h
      have hneg := hsub (C.add_mem hx hy) hx h
      rw [sub_add_cancel_left] at hneg
      apply hne
      apply hker
      intro i
      have h₁ := (hC _).mp hy i
      have h₂ := (hC _).mp hneg i
      rw [map_neg] at h₂
      omega
  let atoms := {x : G | x ∈ C ∧ x ≠ 0 ∧
    ¬ ∃ y z : G, y ∈ C ∧ z ∈ C ∧ y ≠ 0 ∧ z ≠ 0 ∧ y + z = x}
  have ha : IsAntichain (fun x y => v x ≤ v y) atoms := by
    intro x hx y hy hne h
    exact hy.2.2 ⟨x, y - x, hx.1, hsub hx.1 hy.1 h, hx.2.1,
      sub_ne_zero.mpr hne.symm, add_sub_cancel x y⟩
  have hfin := ha.finite_of_wellQuasiOrdered (fun a => wellQuasiOrdered_le (v ∘ a))
  refine (AddSubmonoid.fg_iff C).mpr ⟨atoms, le_antisymm ?_ ?_, hfin⟩
  · exact AddSubmonoid.closure_le.mpr fun _ hx => hx.1
  · intro x
    induction x using (InvImage.wf v wellFounded_lt).induction with
    | h x ih =>
      intro hx
      by_cases h0 : x = 0
      · exact h0 ▸ (AddSubmonoid.closure atoms).zero_mem
      by_cases h : ∃ y z : G, y ∈ C ∧ z ∈ C ∧ y ≠ 0 ∧ z ≠ 0 ∧ y + z = x
      · obtain ⟨y, z, hy, hz, hy0, hz0, rfl⟩ := h
        have hzy : v z < v (y + z) := by rw [add_comm]; exact hlt hz hy hy0
        exact (AddSubmonoid.closure atoms).add_mem (ih y (hlt hy hz hz0) hy) (ih z hzy hz)
      · exact AddSubmonoid.subset_closure ⟨hx, h0, h⟩

/-- The degree, retained exponents and all subset inequalities distinguish
labels when the map from the residual lattice is injective. In particular,
the saturated monoid of integral labels is finitely generated. -/
theorem labelCone_fg {ι M : Type} [Fintype ι] [AddCommGroup M]
    (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℤ) (n : ℕ) (hL : Function.Injective L) :
    (labelCone L lam d n).FG := by
  let f : Unit ⊕ Fin n ⊕ Finset ι → Label M n →+ ℤ :=
    Sum.elim (fun _ => AddMonoidHom.fst _ _) (Sum.elim
      (fun j => (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) j).comp
        ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
      (labelHalfspace L lam d))
  apply fg_of_halfspaces _ f
  · intro p
    rw [mem_labelCone_halfspaces]
    constructor
    · rintro ⟨hm, hk, hI⟩ (_ | j | I)
      · exact hm
      · exact hk j
      · exact hI I
    · intro h
      exact ⟨h (.inl ()), fun j => h (.inr (.inl j)), fun I => h (.inr (.inr I))⟩
  · intro p hp
    have hm : p.1 = 0 := hp (.inl ())
    have hk : p.2.2 = 0 := funext fun j => hp (.inr (.inl j))
    refine Prod.ext hm (Prod.ext (hL ?_) hk)
    change L p.2.1 = L 0
    rw [map_zero]
    funext i
    have hi : labelHalfspace L lam d {i} p = 0 := hp (.inr (.inr {i}))
    simpa [labelHalfspace, labelWeight, hm, hk] using hi

end Cutting.Degeneration

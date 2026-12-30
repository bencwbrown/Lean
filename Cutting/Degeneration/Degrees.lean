module

public import Cutting.Degeneration.Graded
public import Cutting.Hypertoric.Support
public import Cutting.Degeneration.BaseChange

/-!
# Finiteness in tensor degree and the refined multiplicity

The boundedness condition is used through incomparability, as in
'Cutting.Hypertoric.incomparable_of_bounded_region'. Flatness of the
individual pieces and the multiplicity calculation do not need it.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric MvPolynomial

variable {ι M R : Type} [Fintype ι] [AddCommGroup M] [CommRing R] {r n : ℕ}
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

/-- Incomparability of evaluations at tensor degree one works in all degrees,
including degree zero, since the common translation cancels. -/
theorem support_finite
    (hb : ∀ x y, (∀ i, (lam + L x) i ≤ (lam + L y) i) → x = y) (m : ℕ) :
    {x | slack (labelWeight L lam m x) ≤ m*d}.Finite := by
  apply finite_slack_sublevel
  intro x y h
  apply hb
  intro i
  have hi := h i
  simp only [labelWeight, Pi.add_apply] at hi ⊢
  exact add_le_add_right (le_of_add_le_add_left hi) _

theorem degree_zero_label
    (hb : ∀ x y, (∀ i, (lam + L x) i ≤ (lam + L y) i) → x = y)
    (a : labelCone L lam d n) (hm : a.val.1 = 0) : a.val = 0 := by
  obtain ⟨_, hk, he⟩ := (mem_labelCone L lam d a.val).mp a.property
  simp only [labelWeight, hm, zero_smul, zero_add, zero_mul] at he
  have hsum : 0 ≤ ∑ j, a.val.2.2 j := Finset.sum_nonneg fun j _ => hk j
  have hs : slack (L a.val.2.1) = 0 := by omega
  refine Prod.ext hm (Prod.ext ?_ ?_)
  · symm
    apply hb
    intro i
    have hi : (-(L a.val.2.1 i)).toNat ≤ slack (L a.val.2.1) :=
      Finset.single_le_sum_of_canonicallyOrdered (f := fun j => (-(L a.val.2.1 j)).toNat)
        (Finset.mem_univ i)
    change (lam + L 0) i ≤ (lam + L a.val.2.1) i
    simp only [map_zero, Pi.add_apply, Pi.zero_apply]
    omega
  · funext j
    have hj := Finset.single_le_sum (f := a.val.2.2) (fun i _ => hk i) (Finset.mem_univ j)
    change a.val.2.2 j = 0
    have := hk j
    omega

variable (F : ι → Coeff R (r+1)) (β : ι → ℤ) (D h : ℕ)

/-- The span of the degree-D standard monomials at fixed y exponent h. -/
def auxPiece : Submodule R (PairRing F) :=
  Submodule.span R (Set.range fun k : FixedAuxIndex r (slack β) D h =>
    standard F β D k.val)

def auxBasis : Module.Basis (FixedAuxIndex r (slack β) D h) R (auxPiece F β D h) :=
  Module.Basis.span ((independent_standard F β D).comp
    (fun k : FixedAuxIndex r (slack β) D h => k.val) Subtype.val_injective)

theorem auxPiece_flat : Module.Flat R (auxPiece F β D h) := by
  let _ := Module.Free.of_basis (auxBasis F β D h)
  infer_instance

theorem auxPiece_rank [Nontrivial R] :
    Module.finrank R (auxPiece F β D h) =
      if slack β + h ≤ D then (D - slack β - h + r).choose r else 0 := by
  rw [Module.finrank_eq_nat_card_basis (auxBasis F β D h), card_fixedAuxIndex]

theorem auxBasis_apply (k : FixedAuxIndex r (slack β) D h) :
    (auxBasis F β D h k).val = standard F β D k.val :=
  congrArg Subtype.val (Module.Basis.span_apply
    ((independent_standard F β D).comp
      (fun j : FixedAuxIndex r (slack β) D h => j.val) Subtype.val_injective) k)

/-- Evaluation preserves each basis element with its complete exponent vector. -/
theorem specialize_auxBasis (A : ι → Fin r → R) (t : R)
    (k : FixedAuxIndex r (slack β) D h) :
    specialize A t (auxBasis (family A) β D h k).val = (auxBasis (axis A t) β D h k).val := by
  rw [auxBasis_apply, auxBasis_apply, standard, standard, specialize_word]

end Cutting.Degeneration

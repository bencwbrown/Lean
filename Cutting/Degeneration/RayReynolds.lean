module

public import Cutting.Degeneration.SemiInvariants

/-!
# A Reynolds projection onto the tagged semi-invariant algebra

On the coefficient of tensor degree m, retain the character mχ.
The sum of these projections lands in the ray. Multiplication by
a ray element commutes with the projection because shifting degree
by k and shifting character by kχ leave the same selection rule.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric AddMonoidAlgebra

variable {ι M R : Type} [Fintype ι] [AddCommGroup M] [CommRing R] {n : ℕ}
  (F : ι → Coeff R n) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)
  (hF : ∀ i, (F i).IsHomogeneous 1)

def rayProject : Tagged F →+ Tagged F where
  toFun f := f.coeff.sum fun m v =>
    single m ((pairCoaction F L hF v).coeff (cuttingWeight L ((m : ℤ) • lam) (m*d)))
  map_zero' := by simp
  map_add' := by
    intro f g
    rw [coeff_add]
    apply Finsupp.sum_add_index
    · simp
    · simp [single_add]

theorem rayProject_single (m : ℕ) (v : PairRing F) :
    rayProject F L lam d hF (single m v) =
      single m ((pairCoaction F L hF v).coeff (cuttingWeight L ((m : ℤ) • lam) (m*d))) := by
  simp [rayProject]

theorem rayProject_mem (f : Tagged F) :
    rayProject F L lam d hF f ∈ ray F L lam d hF := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Subalgebra.zero_mem _
  | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | single m v => rw [rayProject_single]; exact pairCoaction_coeff_mem F L lam d hF m v

theorem rayProject_fixed (f : ray F L lam d hF) :
    rayProject F L lam d hF f.val = f.val := by
  change f.val.coeff.sum (fun m v =>
    single m ((pairCoaction F L hF v).coeff (cuttingWeight L ((m : ℤ) • lam) (m*d)))) = _
  conv_rhs => rw [← sum_coeff_single f.val]
  apply Finset.sum_congr rfl
  intro m _
  dsimp only
  rw [(mem_ray_iff_semiInvariant F L lam d hF _).mp f.property m,
    coeff_single, Finsupp.single_eq_same]

omit [Fintype ι] in
private theorem ray_weight_add (m k : ℕ) :
    cuttingWeight L (((m+k : ℕ) : ℤ) • lam) ((m+k)*d) =
      cuttingWeight L ((m : ℤ) • lam) (m*d) + cuttingWeight L ((k : ℤ) • lam) (k*d) := by
  simp only [cuttingWeight, Nat.cast_add, add_smul, map_add, add_mul, Prod.mk_add_mk]

private theorem rayProject_single_mul (m : ℕ) (u : PairRing F)
    (hu : pairCoaction F L hF u = single (cuttingWeight L ((m : ℤ) • lam) (m*d)) u)
    (g : Tagged F) :
    rayProject F L lam d hF (single m u * g) = single m u * rayProject F L lam d hF g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, mul_zero, map_zero]
  | add g h hg hh => rw [mul_add, map_add, map_add, mul_add, hg, hh]
  | single k v =>
    rw [single_mul_single, rayProject_single, map_mul, hu, ray_weight_add,
      coeff_single_mul_add, rayProject_single, single_mul_single]

theorem rayProject_mul (f : ray F L lam d hF) (g : Tagged F) :
    rayProject F L lam d hF (f.val * g) = f.val * rayProject F L lam d hF g := by
  rw [← sum_coeff_single f.val, Finsupp.sum, Finset.sum_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact rayProject_single_mul F L lam d hF m _
    ((mem_ray_iff_semiInvariant F L lam d hF _).mp f.property m) g

/-- The additive splitting of the inclusion of the ray. -/
def rayReynolds : Tagged F →+ ray F L lam d hF where
  toFun f := ⟨_, rayProject_mem F L lam d hF f⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ f g)

theorem rayReynolds_fixed (f : ray F L lam d hF) :
    rayReynolds F L lam d hF f.val = f :=
  Subtype.ext (rayProject_fixed F L lam d hF f)

theorem rayReynolds_mul (f : ray F L lam d hF) (g : Tagged F) :
    rayReynolds F L lam d hF (f.val * g) = f * rayReynolds F L lam d hF g :=
  Subtype.ext (rayProject_mul F L lam d hF f g)

end Cutting.Degeneration

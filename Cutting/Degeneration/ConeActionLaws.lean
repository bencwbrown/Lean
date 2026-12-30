module

public import Cutting.Degeneration.ConeOperation
public import Cutting.Degeneration.TorusGroupLaws

/-!
# Unit and associativity of the algebraic torus action

For maps from W, lift the projective coordinate once to the cone over
Γ(W, ⊤). Both translations now act on that same cone and we can compose
them there. This checks the action on boundary strata as well as on the
open torus, with no density argument about rational points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {ι M K : Type} [AddCommGroup M] [Field K] (L : M →+ (ι → ℤ))
  (lam : ι → ℤ) (d n : ℕ) {W : Scheme.{0}}

local notation "Λ" => torusLattice M n

/-- A point over W acts by its character values in the global functions of W. -/
theorem coneOperation_at (b : W ⟶ Spec (CommRingCat.of K))
    (t : W ⟶ splitTorus K Λ) (x : W ⟶ coneModel L lam d n K)
    (h : t ≫ torusBase K Λ = x ≫ coneBase L lam d n K)
    (hb : x ≫ coneBase L lam d n K = b)
    (z : W ⟶ coneModel L lam d n Γ(W, ⊤))
    (hz : z ≫ coneBase L lam d n Γ(W, ⊤) = W.toSpecΓ)
    (hx : z ≫ coneProjMap L lam d n (specEval b) = x) :
    (coneOperation K L lam d n).onPoint t x h =
      z ≫ (torusAut Γ(W, ⊤) L lam d n (evalChar (specEval t))).hom ≫
        coneProjMap L lam d n (specEval b) := by
  refine coneOperation_eval L lam d n (specEval b) (specEval t) ?_ t x h z ?_ hx
  · rw [← specEval_comp]
    exact congrArg specEval (h.trans hb)
  · rw [← Category.assoc, hz, specEval_fac]

variable (K)

theorem coneOperation_identity : (coneOperation K L lam d n).Identity := by
  intro W x
  let b := x ≫ coneBase L lam d n K
  obtain ⟨z, hx, hz⟩ := (coneProjMap_isPullback L lam d n (specEval b)).exists_lift
    x W.toSpecΓ (specEval_fac b).symm
  rw [coneOperation_at L lam d n b _ x _ rfl z hz hx, torusPoint_one,
    torusAut_zero, Category.id_comp, hx]

set_option maxHeartbeats 600000 in
theorem coneOperation_assoc : (coneOperation K L lam d n).Associative := by
  intro W t u x h k
  let a := coneOperation K L lam d n
  let b := x ≫ coneBase L lam d n K
  obtain ⟨z, hx, hz⟩ := (coneProjMap_isPullback L lam d n (specEval b)).exists_lift
    x W.toSpecΓ (specEval_fac b).symm
  let v := (torusAut Γ(W, ⊤) L lam d n (evalChar (specEval u))).hom
  have hv : (z ≫ v) ≫ coneBase L lam d n Γ(W, ⊤) = W.toSpecΓ := by
    unfold v coneBase
    rw [Category.assoc, torusAut_over, hz]
  have hu : (z ≫ v) ≫ coneProjMap L lam d n (specEval b) = a.onPoint u x k := by
    rw [Category.assoc]
    exact (coneOperation_at L lam d n b u x k rfl z hz hx).symm
  have hc : evalChar (specEval t) + evalChar (specEval u) =
      evalChar (specEval u) + evalChar (specEval t) :=
    AddMonoidHom.ext fun _ => add_comm _ _
  rw [coneOperation_at L lam d n b _ x _ rfl z hz hx,
    coneOperation_at L lam d n b t _ _ (a.onPoint_over u x k) (z ≫ v) hv hu,
    torusPoint_mul, hc, torusAut_add, Category.assoc, Category.assoc]

end Cutting.Degeneration

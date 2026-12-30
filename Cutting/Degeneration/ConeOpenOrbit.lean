module

public import Cutting.Degeneration.ConeActionLaws
public import Cutting.Degeneration.TorusChartEval

/-!
# The open orbit of the algebraic action

The chart at a strict monomial identifies the open orbit with the
character spectrum. After lifting to the global functions on a test
scheme, a section of this chart is given by evaluation at its character
values. The universal operation multiplies these values.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {ι M K : Type} [AddCommGroup M] [Field K] (L : M →+ (ι → ℤ))
  (lam : ι → ℤ) (d n : ℕ) (p : labelCone L lam d n) (hp : StrictLabel L lam d n p)

local notation "Λ" => torusLattice M n

private theorem recover_point {W : Scheme.{0}} (b : W ⟶ Spec (CommRingCat.of K))
    (u : W ⟶ splitTorus K Λ) (hu : u ≫ torusBase K Λ = b) :
    charPoint b (evalChar (specEval u)) = u :=
  torusPoint_ext ((charPoint_over _ _).trans hu.symm) (charPoint_char _ _)

set_option maxHeartbeats 700000 in
theorem coneOperation_onTorus {W : Scheme.{0}} (t u : W ⟶ splitTorus K Λ)
    (h : t ≫ torusBase K Λ = u ≫ torusBase K Λ) :
    (coneOperation K L lam d n).onPoint t (u ≫ torusι K L lam d n p hp)
        (by rw [Category.assoc, coneBase, torusι_over]; exact h) =
      (pullback.lift t u h ≫ torusMul K Λ) ≫ torusι K L lam d n p hp := by
  let b := u ≫ torusBase K Λ
  let χ := evalChar (specEval t)
  let ψ := evalChar (specEval u)
  let v := pullback.lift t u h ≫ torusMul K Λ
  have hv : v ≫ torusBase K Λ = b := (torusProduct_over t u h).trans h
  let R : Type := Γ(W, ⊤)
  let _ : CommRing R := inferInstanceAs (CommRing Γ(W, ⊤))
  let z := W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (charEvaluation (RingHom.id R) ψ)) ≫
    torusι R L lam d n p hp
  have hz : z ≫ coneBase L lam d n R = W.toSpecΓ := by
    unfold z coneBase
    rw [Category.assoc, Category.assoc, torusι_eval_over, Category.comp_id]
  have hx : z ≫ coneProjMap L lam d n (specEval b) = u ≫ torusι K L lam d n p hp := by
    unfold z
    rw [Category.assoc, Category.assoc, torusι_eval_change, ← Category.assoc]
    exact congrArg (fun a => a ≫ torusι K L lam d n p hp) (recover_point n b u rfl)
  have hb : (u ≫ torusι K L lam d n p hp) ≫ coneBase L lam d n K = b := by
    rw [Category.assoc, coneBase, torusι_over]
  have hm : charPoint b (χ + ψ) = v := by
    have hc : evalChar (specEval v) = χ + ψ := torusPoint_mul t u h
    rw [← hc]
    exact recover_point n b v hv
  rw [coneOperation_at L lam d n b t _ _ hb z hz hx]
  unfold z
  rw [Category.assoc, Category.assoc, torusι_eval_translate_assoc, torusι_eval_change,
    ← Category.assoc]
  exact congrArg (fun a => a ≫ torusι K L lam d n p hp) hm

variable (K)

/-- Multiplication on T × T followed by the open immersion equals the action. -/
theorem coneOperation_extends :
    (coneOperation K L lam d n).Extends (torusι K L lam d n p hp)
      (torusι_over L lam d n K p hp) := by
  unfold TorusOperation.Extends
  rw [coneOperation_onTorus L lam d n p hp _ _ pullback.condition]
  simp

set_option maxHeartbeats 500000 in
/-- The algebraic action on the cone model with its chosen dense orbit. -/
def coneDenseAction [Fintype ι] (hL : Function.Injective L) (p : labelCone L lam d n)
    (hp : StrictLabel L lam d n p) : DenseTorusAction (coneBase L lam d n K) Λ where
  toTorusOperation := coneOperation K L lam d n
  identity := coneOperation_identity K L lam d n
  assoc := coneOperation_assoc K L lam d n
  ι := torusι K L lam d n p hp
  isOpen := (torusι_spec K L lam d n hL p hp).2.1
  dense := (torusι_spec K L lam d n hL p hp).2.2.1
  ι_over := torusι_over L lam d n K p hp
  equivariant := coneOperation_extends K L lam d n p hp

end Cutting.Degeneration

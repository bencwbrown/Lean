module

public import Cutting.Degeneration.TorusAction

/-!
# Universal characters of the group algebra

At the universal point the value of a character is the corresponding
Laurent monomial. A homomorphism out of the group algebra is determined
by these values and its restriction to constants.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open AddMonoidAlgebra

variable {K R S Λ : Type} [CommRing K] [CommRing R] [CommRing S] [AddCommGroup Λ]

/-- Evaluate a character at a point of Spec K[Λ], retaining its inverse. -/
def evalChar (f : AddMonoidAlgebra K Λ →+* R) : Λ →+ Additive Rˣ where
  toFun l := Additive.ofMul ⟨f (single l 1), f (single (-l) 1),
    by rw [← map_mul, single_mul_single, add_neg_cancel, one_mul]; exact map_one f,
    by rw [← map_mul, single_mul_single, neg_add_cancel, one_mul]; exact map_one f⟩
  map_zero' := by
    apply Additive.toMul.injective
    exact Units.ext (map_one f)
  map_add' x y := by
    apply Additive.toMul.injective
    apply Units.ext
    change f (single (x + y) 1) = f (single x 1) * f (single y 1)
    rw [← map_mul, single_mul_single, one_mul]

theorem evalChar_apply (f : AddMonoidAlgebra K Λ →+* R) (l : Λ) :
    ((evalChar f l).toMul : R) = f (single l 1) := rfl

/-- The identity map of the group algebra, viewed as its universal point. -/
def universalChar (K Λ : Type) [CommRing K] [AddCommGroup Λ] :
    Λ →+ Additive (AddMonoidAlgebra K Λ)ˣ :=
  evalChar (RingHom.id _)

theorem universalChar_apply (K : Type) [CommRing K] (l : Λ) :
    ((universalChar K Λ l).toMul : AddMonoidAlgebra K Λ) = single l 1 := rfl

/-- Extend a system of character values by linearity over the given scalar map. -/
def charEvaluation (k : K →+* R) (χ : Λ →+ Additive Rˣ) : AddMonoidAlgebra K Λ →+* R :=
  letI := k.toAlgebra
  (AddMonoidAlgebra.lift K R Λ
    { toFun := fun l => ((χ l.toAdd).toMul : R)
      map_one' := by rw [toAdd_one, map_zero, toMul_zero, Units.val_one]
      map_mul' := fun x y => by rw [toAdd_mul, map_add, toMul_add, Units.val_mul] }).toRingHom

theorem charEvaluation_single (k : K →+* R) (χ : Λ →+ Additive Rˣ) (l : Λ) (c : K) :
    charEvaluation k χ (single l c) = k c * ((χ l).toMul : R) := by
  let _ := k.toAlgebra
  unfold charEvaluation
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, lift_single]
  rfl

theorem charEvaluation_scalar (k : K →+* R) (χ : Λ →+ Additive Rˣ) :
    (charEvaluation k χ).comp (algebraMap K (AddMonoidAlgebra K Λ)) = k := by
  ext c
  change charEvaluation k χ (single 0 c) = _
  rw [charEvaluation_single, map_zero, toMul_zero, Units.val_one, mul_one]

theorem char_hom_ext {f g : AddMonoidAlgebra K Λ →+* R}
    (h : f.comp (algebraMap K (AddMonoidAlgebra K Λ)) =
      g.comp (algebraMap K (AddMonoidAlgebra K Λ)))
    (hl : ∀ l, f (single l 1) = g (single l 1)) : f = g := by
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | single l c =>
    have hc : f (single 0 c) = g (single 0 c) := DFunLike.congr_fun h c
    rw [show single l c = single 0 c * single l 1 by rw [single_mul_single, zero_add, mul_one],
      map_mul, map_mul, hc, hl]

end Cutting.Degeneration

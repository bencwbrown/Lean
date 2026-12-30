module

public import Cutting.Degeneration.SpecPoints
public import Cutting.Degeneration.UniversalCharacter
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The group operations on the character spectrum

The spectrum of the group algebra represents systems of unit values
for the characters. Multiplying the two universal systems of values on
the fibre product gives a morphism over the ground ring. We compute
its effect on points with values in arbitrary schemes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

abbrev splitTorus (K Λ : Type) [CommRing K] [AddCommGroup Λ] :=
  Spec (CommRingCat.of (AddMonoidAlgebra K Λ))

abbrev torusBase (K Λ : Type) [CommRing K] [AddCommGroup Λ] :
    splitTorus K Λ ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (S := AddMonoidAlgebra K Λ) (algebraMap K (AddMonoidAlgebra K Λ)))

variable {K Λ : Type} [CommRing K] [AddCommGroup Λ] {W : Scheme.{0}}

/-- Realise a system of character values as a point over a specified base map. -/
def charPoint (k : W ⟶ Spec (CommRingCat.of K)) (χ : Λ →+ Additive Γ(W, ⊤)ˣ) :
    W ⟶ splitTorus K Λ :=
  W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (charEvaluation (specEval k) χ))

theorem specEval_charPoint (k : W ⟶ Spec (CommRingCat.of K)) (χ : Λ →+ Additive Γ(W, ⊤)ˣ) :
    specEval (charPoint k χ) = charEvaluation (specEval k) χ := by
  rw [charPoint, specEval_comp, specEval_toSpecΓ, RingHom.id_comp]

@[reassoc]
theorem charPoint_over (k : W ⟶ Spec (CommRingCat.of K)) (χ : Λ →+ Additive Γ(W, ⊤)ˣ) :
    charPoint k χ ≫ torusBase K Λ = k := by
  apply specEval_injective
  rw [torusBase, specEval_comp, specEval_charPoint, charEvaluation_scalar]

theorem charPoint_char (k : W ⟶ Spec (CommRingCat.of K)) (χ : Λ →+ Additive Γ(W, ⊤)ˣ) :
    evalChar (specEval (charPoint k χ)) = χ := by
  rw [specEval_charPoint]
  apply AddMonoidHom.ext
  intro l
  apply Additive.toMul.injective
  apply Units.ext
  rw [evalChar_apply, charEvaluation_single, map_one, one_mul]

theorem torusPoint_ext {t u : W ⟶ splitTorus K Λ}
    (hk : t ≫ torusBase K Λ = u ≫ torusBase K Λ)
    (hχ : evalChar (specEval t) = evalChar (specEval u)) : t = u := by
  apply specEval_injective
  apply char_hom_ext
  · rw [← specEval_comp, ← specEval_comp]
    exact congrArg specEval hk
  · intro l
    rw [← evalChar_apply, ← evalChar_apply (specEval u), hχ]

section Operations

variable (K Λ : Type) [CommRing K] [AddCommGroup Λ]

/-- Unit section. -/
def torusOne : Spec (CommRingCat.of K) ⟶ splitTorus K Λ := charPoint (𝟙 _) 0

/-- Multiplication, defined on the fibre product of two copies of the torus. -/
def torusMul : pullback (torusBase K Λ) (torusBase K Λ) ⟶ splitTorus K Λ :=
  charPoint (pullback.fst _ _ ≫ torusBase K Λ)
    (evalChar (specEval (pullback.fst _ _)) + evalChar (specEval (pullback.snd _ _)))

/-- Inversion of every character value. -/
def torusInv : splitTorus K Λ ⟶ splitTorus K Λ :=
  charPoint (torusBase K Λ) (-evalChar (specEval (𝟙 (splitTorus K Λ))))

@[reassoc]
theorem torusOne_over : torusOne K Λ ≫ torusBase K Λ = 𝟙 _ := charPoint_over _ _

@[reassoc]
theorem torusMul_over :
    torusMul K Λ ≫ torusBase K Λ = pullback.fst _ _ ≫ torusBase K Λ := charPoint_over _ _

@[reassoc]
theorem torusInv_over : torusInv K Λ ≫ torusBase K Λ = torusBase K Λ := charPoint_over _ _

end Operations

theorem torusPoint_one (k : W ⟶ Spec (CommRingCat.of K)) (Λ : Type) [AddCommGroup Λ] :
    evalChar (specEval (k ≫ torusOne K Λ)) = 0 := by
  apply AddMonoidHom.ext
  intro l
  apply Additive.toMul.injective
  apply Units.ext
  rw [evalChar_apply, specEval_precomp, RingHom.comp_apply, ← evalChar_apply, torusOne,
    charPoint_char, AddMonoidHom.zero_apply, toMul_zero, Units.val_one, map_one]
  rfl

theorem torusPoint_mul (t u : W ⟶ splitTorus K Λ)
    (h : t ≫ torusBase K Λ = u ≫ torusBase K Λ) :
    evalChar (specEval (pullback.lift t u h ≫ torusMul K Λ)) =
      evalChar (specEval t) + evalChar (specEval u) := by
  apply AddMonoidHom.ext
  intro l
  apply Additive.toMul.injective
  apply Units.ext
  rw [evalChar_apply, specEval_precomp, RingHom.comp_apply, ← evalChar_apply, torusMul,
    charPoint_char, AddMonoidHom.add_apply, toMul_add, Units.val_mul, map_mul,
    evalChar_apply, evalChar_apply, ← RingHom.comp_apply, ← RingHom.comp_apply,
    ← specEval_precomp, ← specEval_precomp, pullback.lift_fst, pullback.lift_snd]
  rfl

theorem torusPoint_inv (t : W ⟶ splitTorus K Λ) :
    evalChar (specEval (t ≫ torusInv K Λ)) = -evalChar (specEval t) := by
  apply AddMonoidHom.ext
  intro l
  apply Additive.toMul.injective
  apply Units.ext
  rw [evalChar_apply, specEval_precomp, RingHom.comp_apply, ← evalChar_apply, torusInv,
    charPoint_char, AddMonoidHom.neg_apply, ← map_neg, evalChar_apply, ← RingHom.comp_apply,
    ← specEval_precomp, Category.comp_id, AddMonoidHom.neg_apply, ← map_neg, evalChar_apply]

end Cutting.Degeneration

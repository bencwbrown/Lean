module

public import Cutting.Degeneration.UniversalCharacter
public import Cutting.Degeneration.TorusChartChange

/-!
# Evaluation on the torus chart

A character with values in the units of R determines a section over
Spec R. The diagonal automorphism multiplies its character values. These
identities apply to the universal point as well as to field-valued points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
namespace Cutting.Degeneration

variable {ι M : Type} [AddCommGroup M] (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d n : ℕ)

@[reassoc]
theorem torusι_eval_over (R : Type) [CommRing R] (χ : (M × (Fin n → ℤ)) →+ Additive Rˣ)
    (p : labelCone L lam d n) (hp : StrictLabel L lam d n p) :
    Spec.map (CommRingCat.ofHom (charEvaluation (RingHom.id R) χ)) ≫
      torusι R L lam d n p hp ≫ projToBase (coneGrade L lam d n R) = 𝟙 _ := by
  rw [torusι_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp, charEvaluation_scalar,
    CommRingCat.ofHom_id, Spec.map_id]

@[reassoc]
theorem torusι_eval_change {K R : Type} [CommRing K] [CommRing R] (k : K →+* R)
    (χ : (M × (Fin n → ℤ)) →+ Additive Rˣ)
    (p : labelCone L lam d n) (hp : StrictLabel L lam d n p) :
    Spec.map (CommRingCat.ofHom (charEvaluation (RingHom.id R) χ)) ≫
      torusι R L lam d n p hp ≫ coneProjMap L lam d n k =
    Spec.map (CommRingCat.ofHom (charEvaluation k χ)) ≫ torusι K L lam d n p hp := by
  have h : (charEvaluation (RingHom.id R) χ).comp (AddMonoidAlgebra.mapRingHom _ k) =
      charEvaluation k χ := by
    apply RingHom.ext
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]
    | single a c =>
      rw [RingHom.comp_apply, mapRingHom_single, charEvaluation_single, charEvaluation_single]
      rfl
  rw [torusι_change, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

@[reassoc]
theorem torusι_eval_translate (R : Type) [CommRing R] (χ ψ : (M × (Fin n → ℤ)) →+ Additive Rˣ)
    (p : labelCone L lam d n) (hp : StrictLabel L lam d n p) :
    Spec.map (CommRingCat.ofHom (charEvaluation (RingHom.id R) ψ)) ≫
      torusι R L lam d n p hp ≫ (torusAut R L lam d n χ).hom =
    Spec.map (CommRingCat.ofHom (charEvaluation (RingHom.id R) (χ + ψ))) ≫
      torusι R L lam d n p hp := by
  have h : (charEvaluation (RingHom.id R) ψ).comp (diagonalAction χ).toRingHom =
      charEvaluation (RingHom.id R) (χ + ψ) := by
    apply RingHom.ext
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]
    | single a c =>
      change charEvaluation (RingHom.id R) ψ (diagonalAction χ (single a c)) = _
      rw [diagonalAction_single, charEvaluation_single, charEvaluation_single,
        RingHom.id_apply, RingHom.id_apply, AddMonoidHom.add_apply, toMul_add,
        Units.val_mul, mul_assoc]
  rw [torusι_action, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

end Cutting.Degeneration

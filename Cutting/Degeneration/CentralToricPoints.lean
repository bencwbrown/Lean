module

public import Cutting.Degeneration.Theorem21Proj

/-!
# Points of the toric central fibre

The isomorphism in Theorem 2.1 commutes with the structure maps over
the field. Postcomposing a section with it therefore gives a section
of the projective scheme of the lattice-point algebra, and conversely.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration

def sectionEquivOfIso {X Y B : Scheme.{0}} (f : X ⟶ B) (g : Y ⟶ B)
    (e : X ≅ Y) (he : e.hom ≫ g = f) :
    {p : B ⟶ X // p ≫ f = 𝟙 _} ≃ {p : B ⟶ Y // p ≫ g = 𝟙 _} where
  toFun p := ⟨p.val ≫ e.hom, by rw [Category.assoc, he, p.property]⟩
  invFun q := ⟨q.val ≫ e.inv, by
    rw [Category.assoc, ← he, ← Category.assoc e.inv, e.inv_hom_id, Category.id_comp,
      q.property]⟩
  left_inv p := by
    apply Subtype.ext
    change (p.val ≫ e.hom) ≫ e.inv = p.val
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  right_inv q := by
    apply Subtype.ext
    change (q.val ≫ e.inv) ≫ e.hom = q.val
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [Field K] {n : ℕ}
  (A : ι → Fin n → K) (D : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

set_option maxHeartbeats 500000 in
def centralToricPoints (hD : Function.Injective D) :
    {p : Spec (CommRingCat.of K) ⟶ schemeFibre A D lam d 0 //
      p ≫ fibreToBase A D lam d 0 = 𝟙 _} ≃
    {p : Spec (CommRingCat.of K) ⟶ Proj (coneGrade D lam d (n+1) K) //
      p ≫ projToBase (coneGrade D lam d (n+1) K) = 𝟙 _} :=
  sectionEquivOfIso (fibreToBase A D lam d 0) (projToBase (coneGrade D lam d (n+1) K))
    (centralFibreIso A D lam d hD) (centralFibreIso_over A D lam d hD)

end Cutting.Degeneration

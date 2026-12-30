module

public import Cutting.Degeneration.ConeOperation

/-!
# Coordinates of the action and its restrictions to constant points

Under the pullback comparison the action is induced by the graded
coaction. Evaluating the torus factor at a K-point recovers the original
automorphism on the whole projective spectrum.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {ι M : Type} [AddCommGroup M] (K : Type) [Field K] (L : M →+ (ι → ℤ))
  (lam : ι → ℤ) (d n : ℕ)

local notation "Λ" => torusLattice M n
local notation "D" => AddMonoidAlgebra K Λ

/-- The explicit formula on the pullback model before changing to the categorical product. -/
theorem coneOperation_coaction :
    ∃ h, (coneProjMap_isPullback L lam d n (algebraMap K D)).flip.isoPullback.hom ≫
      (coneOperation K L lam d n).act = Proj.map (coneCoaction L lam d n K) h := by
  unfold coneOperation
  dsimp only
  rw [Iso.hom_inv_id_assoc]
  unfold coneProjMap torusAut gradedProjIso
  dsimp only
  rw [← Proj.map_comp]
  exact ⟨_, rfl⟩

/-- Restriction at a K-point agrees as a morphism with the earlier translation. -/
theorem coneOperation_constant (χ : Λ →+ Additive Kˣ) :
    let t := Spec.map (CommRingCat.ofHom (charEvaluation (RingHom.id K) χ))
    let π := coneBase L lam d n K
    (coneOperation K L lam d n).onPoint (π ≫ t) (𝟙 _)
      (by
        unfold t torusBase
        rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, charEvaluation_scalar,
          CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, Category.id_comp]) =
      (torusAut K L lam d n χ).hom := by
  intro t π
  have hc : evalChar (charEvaluation (RingHom.id K) χ) = χ := by
    apply AddMonoidHom.ext
    intro l
    apply Additive.toMul.injective
    apply Units.ext
    rw [evalChar_apply, charEvaluation_single, map_one, one_mul]
  rw [coneOperation_eval L lam d n (RingHom.id K) (charEvaluation (RingHom.id K) χ)
    (charEvaluation_scalar _ _) _ _ _ (𝟙 _) (Category.id_comp _)
    (by rw [Category.id_comp, coneProjMap_id]), hc, coneProjMap_id,
    Category.id_comp, Category.comp_id]

end Cutting.Degeneration

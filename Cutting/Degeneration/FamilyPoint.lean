module

public import Cutting.Degeneration.ClosedProjFibre
public import Cutting.Degeneration.ProjectiveFamily

/-!
# Complex points of the total space with fixed parameter

A section over Spec K of the scheme-theoretic fibre is equivalently a
point of the total family whose image in the affine line is precisely
the prescribed parameter. This follows directly from the pullback.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

def pullbackSectionEquiv {X T B : Scheme.{0}} (π : X ⟶ B) (t : T ⟶ B) :
    {p : T ⟶ pullback π t // p ≫ pullback.snd π t = 𝟙 T} ≃
      {p : T ⟶ X // p ≫ π = t} where
  toFun p := ⟨p.val ≫ pullback.fst π t, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, p.property, Category.id_comp]⟩
  invFun p := ⟨pullback.lift p.val (𝟙 T) (by rw [p.property, Category.id_comp]),
    pullback.lift_snd _ _ _⟩
  left_inv p := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans p.property.symm
  right_inv _ := Subtype.ext (pullback.lift_fst _ _ _)

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [Field K] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

set_option maxHeartbeats 500000

def fibrePointEquiv (t : K) :
    {p : Spec (CommRingCat.of K) ⟶ schemeFibre A L lam d t //
      p ≫ fibreToBase A L lam d t = 𝟙 _} ≃
    {p : Spec (CommRingCat.of K) ⟶ familyScheme A L lam d //
      p ≫ projFamily A L lam d = parameterPoint t} :=
  pullbackSectionEquiv (projFamily A L lam d) (parameterPoint t)

def closedProjFamilyEquiv [IsAlgClosed K]
    (hb : ∀ x y, (∀ i, (lam + L x) i ≤ (lam + L y) i) → x = y) (t : K) :
    ClosedProj (K := K) (R := ↥(ray (axis A t) L lam d (axis_linear _ _)))
      (fibreGrade A L lam d t) ≃
    {p : Spec (CommRingCat.of K) ⟶ familyScheme A L lam d //
      p ≫ projFamily A L lam d = parameterPoint t} :=
  (closedProjFibreEquiv A L lam d hb t).trans (fibrePointEquiv A L lam d t)

end Cutting.Degeneration

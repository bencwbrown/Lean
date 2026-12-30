module

public import Cutting.Degeneration.PuncturedLine
public import Cutting.Degeneration.UnitScheme
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The product away from the central fibre

Let U be the punctured parameter line. Both sides of the isomorphism
are categorical pullbacks. On the right we take the product over Spec K
with the actual fibre at one. The projection to U is preserved and the
product presentation pulls back along any scheme over U.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

/-- The structure map from the punctured affine line to the ground field. -/
abbrev puncturedToBase (K : Type) [Field K] :=
  Spec.map (CommRingCat.ofHom (algebraMap K (puncturedRing K)))

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [Field K] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

abbrev puncturedFamily := pullback (projFamily A L lam d) (puncturedInclusion K)
abbrev puncturedProjection := pullback.snd (projFamily A L lam d) (puncturedInclusion K)
abbrev puncturedFamilyι := pullback.fst (projFamily A L lam d) (puncturedInclusion K)

abbrev constantFamily := pullback (fibreToBase A L lam d 1) (puncturedToBase K)
abbrev constantProjection := pullback.snd (fibreToBase A L lam d 1) (puncturedToBase K)

theorem puncturedFamily_isOpenImmersion : IsOpenImmersion (puncturedFamilyι A L lam d) :=
  inferInstance

/-- On the total space we remove exactly the image of the scheme fibre at zero. -/
theorem puncturedFamily_range :
    Set.range (puncturedFamilyι A L lam d) =
      (Set.range (pullback.fst (projFamily A L lam d) (parameterPoint (0 : K))))ᶜ := by
  unfold puncturedFamilyι
  rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst, puncturedInclusion_range]
  rfl

variable (hL : Function.Injective L)

set_option maxHeartbeats 600000 in
/-- The global product of Theorem 2.1, obtained by inverting the parameter once. -/
def puncturedProductIso (hL : Function.Injective L) :
    puncturedFamily A L lam d ≅ constantFamily A L lam d :=
  (unitSchemeProduct (puncturedRing K) A L lam d hL (puncturedUnit K)).val

set_option maxHeartbeats 600000 in
@[reassoc]
theorem puncturedProductIso_over :
    (puncturedProductIso A L lam d hL).hom ≫ constantProjection A L lam d =
      puncturedProjection A L lam d :=
  (unitSchemeProduct (puncturedRing K) A L lam d hL (puncturedUnit K)).property

@[reassoc]
theorem puncturedProductIso_inv_over :
    (puncturedProductIso A L lam d hL).inv ≫ puncturedProjection A L lam d =
      constantProjection A L lam d := by
  rw [← puncturedProductIso_over A L lam d hL, Iso.inv_hom_id_assoc]

/-- Pulling back the same product along any W → U requires no flatness of W over U. -/
def puncturedProductBaseChange (hL : Function.Injective L) {W : Scheme.{0}}
    (u : W ⟶ Spec (CommRingCat.of (puncturedRing K))) :
    {j : pullback (projFamily A L lam d) (u ≫ puncturedInclusion K) ≅
        pullback (fibreToBase A L lam d 1) (u ≫ puncturedToBase K) //
      j.hom ≫ pullback.snd _ _ = pullback.snd _ _} :=
  productFurtherBaseChange (puncturedProductIso A L lam d hL)
    (puncturedProductIso_over A L lam d hL) u

end Cutting.Degeneration

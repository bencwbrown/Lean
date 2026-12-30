module

public import Cutting.Degeneration.SchemeFamily
public import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Polynomial.Ideal

/-!
# The punctured parameter line

Inverting the polynomial variable gives precisely the open complement
of the zero section. This describes the base of the trivialisation
as an open subscheme, including its non-closed points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration

variable (K : Type) [Field K]

/-- The coordinate ring of the punctured line. -/
abbrev puncturedRing := Localization.Away (Polynomial.X : Polynomial K)

/-- Inverting the parameter defines an open immersion into the affine line. -/
abbrev puncturedInclusion :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (puncturedRing K)))

theorem puncturedUnit :
    IsUnit (algebraMap (Polynomial K) (puncturedRing K) Polynomial.X) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem puncturedInclusion_isOpenImmersion : IsOpenImmersion (puncturedInclusion K) :=
  inferInstance

theorem puncturedInclusion_opensRange :
    (puncturedInclusion K).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) :=
  Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (Polynomial K)) Polynomial.X

/-- The omitted closed subset is exactly the image of evaluation at zero. -/
theorem puncturedInclusion_range :
    Set.range (puncturedInclusion K) = (Set.range (parameterPoint (0 : K)))ᶜ := by
  change Set.range (PrimeSpectrum.comap (algebraMap (Polynomial K) (puncturedRing K))) =
    (Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : K))))ᶜ
  rw [range_comap_of_surjective _ _ (eval_onto _),
    PrimeSpectrum.localization_away_comap_range _ Polynomial.X]
  simp [Polynomial.ker_evalRingHom]

end Cutting.Degeneration

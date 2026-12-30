module

public import Cutting.Degeneration.Theorem21Proj
public import Cutting.Degeneration.ConePoint
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# The scheme-valued points of the relative Proj fibres

The projective spectrum of the specialised ring and the categorical
fibre are isomorphic by the pullback square of Theorem 2.1. Transport
the closed point through that isomorphism, then use the residue field
at the image to define a section of the fibre over the ground field.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {K : Type} [Field K] [IsAlgClosed K]

/-- An isomorphism of schemes preserves closed points. -/
def closedPointsOfIso {X Y : Scheme.{0}} (e : X ≅ Y) :
    closedPoints X ≃ closedPoints Y := by
  let u := e.schemeIsoToHomeo
  refine u.toEquiv.subtypeEquiv ?_
  intro x
  change IsClosed ({x} : Set X) ↔ IsClosed ({u x} : Set Y)
  rw [← Set.image_singleton, u.isClosed_image]

/-- Convert closed homogeneous primes into actual scheme-valued points,
allowing any presentation of the target as Proj. -/
def closedProjPointEquiv {R : Type} [CommRing R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    {X : Scheme.{0}} (e : Proj 𝒜 ≅ X)
    (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f] :
    ClosedProj 𝒜 ≃ {p : Spec (CommRingCat.of K) ⟶ X // p ≫ f = 𝟙 _} :=
  (closedPointsOfIso e).trans (pointEquivClosedPoint f).symm

/-- The morphism has the prescribed image on the underlying space. -/
theorem closedProjPointEquiv_apply {R : Type} [CommRing R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    {X : Scheme.{0}} (e : Proj 𝒜 ≅ X)
    (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    (p : ClosedProj 𝒜) (a : Spec (CommRingCat.of K)) :
    (closedProjPointEquiv 𝒜 e f p).val a = e.hom p.val :=
  pointOfClosedPoint_apply f (e.hom p.val) ((closedPointsOfIso e p).property) a

variable {ι M : Type} [Fintype ι] [AddCommGroup M] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

set_option maxHeartbeats 500000

/-- Closed points of the specialised ray algebra are precisely the
K-valued points of the categorical fibre over the parameter t. -/
def closedProjFibreEquiv (hb : ∀ x y, (∀ i, (lam + L x) i ≤ (lam + L y) i) → x = y)
    (t : K) :
    ClosedProj (K := K) (R := ↥(ray (axis A t) L lam d (axis_linear _ _)))
      (fibreGrade A L lam d t) ≃
      {p : Spec (CommRingCat.of K) ⟶ schemeFibre A L lam d t //
        p ≫ fibreToBase A L lam d t = 𝟙 _} := by
  have hL : Function.Injective L := fun x y hxy => hb x y (by rw [hxy]; exact fun _ => le_rfl)
  have hp := projFamily_proper A L lam d hb
  have : IsProper (fibreToBase A L lam d t) := inferInstance
  exact closedProjPointEquiv (K := K) (R := ↥(ray (axis A t) L lam d (axis_linear _ _)))
    (fibreGrade A L lam d t)
    (fibre_isPullback A L lam d hL t).isoPullback (fibreToBase A L lam d t)

end Cutting.Degeneration

module

public import Cutting.Degeneration.CentralEvaluation
public import Cutting.Degeneration.SubalgebraProj
public import Cutting.Degeneration.FiniteRay
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The axial degeneration as a family of schemes

The base is affine, so the relative Proj is the projective spectrum of
the graded ray algebra with its structure morphism over K[τ]. The two
pullback squares below compute its scheme fibres. At zero the source of
the square is already the Proj of the lattice-point algebra.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [Field K] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

set_option maxHeartbeats 400000

abbrev projFamily :=
  @subProj (Polynomial K) (Tagged (family A)) _ _ _
    (ray (family A) L lam d (axis_linear _ _)) (familyGrade A L lam d)
    (rayGradedAlgebra (family A) L lam d (axis_linear _ _))

abbrev specialisedProj (t : K) :=
  subProj (R := K) (T := Tagged (axis A t))
    (ray (axis A t) L lam d (axis_linear A t)) (fibreGrade A L lam d t)

abbrev parameterPoint (t : K) := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t))

theorem projFamily_flat (hL : Function.Injective L) : Flat (projFamily A L lam d) := by
  have h := @subProj_flat (Polynomial K) (Tagged (family A)) _ _ _
    (ray (family A) L lam d (axis_linear _ _)) (familyGrade A L lam d)
    (rayGradedAlgebra (family A) L lam d (axis_linear _ _))
    inferInstance inferInstance (ray_flat (family A) L lam d (axis_linear _ _) hL)
  exact h

theorem projFamily_proper (hb : ∀ x y, (∀ i, (lam + L x) i ≤ (lam + L y) i) → x = y) :
    IsProper (projFamily A L lam d) := by
  have h := @subProj_proper (Polynomial K) (Tagged (family A)) _ _ _
    (ray (family A) L lam d (axis_linear _ _)) (familyGrade A L lam d)
    (rayGradedAlgebra (family A) L lam d (axis_linear _ _))
    (ray_finiteType (family A) L lam d (axis_linear _ _))
    (rayGrade_zero_bijective (family A) L lam d (axis_linear _ _) hb)
  exact h

theorem eval_onto (t : K) : Function.Surjective (Polynomial.evalRingHom t) :=
  fun c => ⟨Polynomial.C c, Polynomial.eval_C⟩

/-- The map on Proj induced by evaluating the graded family, with its universal property. -/
def fibreSquare (hL : Function.Injective L) (t : K) :=
  @subProjSquareToSub (Polynomial K) (Tagged (family A)) _ _ _
    (ray (family A) L lam d (axis_linear _ _)) (familyGrade A L lam d)
    (rayGradedAlgebra (family A) L lam d (axis_linear _ _))
    K (Tagged (axis A t)) _ _ _
    (ray (axis A t) L lam d (axis_linear A t)) (fibreGrade A L lam d t)
    (rayGradedAlgebra (axis A t) L lam d (axis_linear A t))
    (rayEval A t L lam d) (Polynomial.evalRingHom t) (eval_onto t)
    (rayEval_scalar A t L lam d) (rayEval_surj A t L lam d hL)
    (Polynomial.X - Polynomial.C t) (by simp) (rayEval_ker A t L lam d hL)

/-- At zero the target of the graded homomorphism is the cone algebra itself. -/
def centralSquare (hL : Function.Injective L) :=
  @subProjSquare (Polynomial K) (Tagged (family A)) _ _ _
    (ray (family A) L lam d (axis_linear _ _)) (familyGrade A L lam d)
    (rayGradedAlgebra (family A) L lam d (axis_linear _ _))
    K (AddMonoidAlgebra K (labelCone L lam d (r+1))) _ _ _
    (coneGrade L lam d (r+1) K) inferInstance (centralEval A L lam d hL) (Polynomial.evalRingHom 0)
    (eval_onto 0) (centralEval_scalar A L lam d hL) (centralEval_surj A L lam d hL)
    Polynomial.X (by simp) (centralEval_ker A L lam d hL)

variable (hL : Function.Injective L)

theorem fibre_isPullback (t : K) :
    IsPullback (fibreSquare A L lam d hL t).val (specialisedProj A L lam d t)
      (projFamily A L lam d) (parameterPoint t) :=
  (fibreSquare A L lam d hL t).property

theorem central_isPullback :
    IsPullback (centralSquare A L lam d hL).val (projToBase (coneGrade L lam d (r+1) K))
      (projFamily A L lam d) (parameterPoint (0 : K)) :=
  (centralSquare A L lam d hL).property

/-- Identify the categorical fibre with the Proj of the integral cone over P_d. -/
def centralFibreIso (hL : Function.Injective L) :
    pullback (projFamily A L lam d) (parameterPoint (0 : K)) ≅
      Proj (coneGrade L lam d (r+1) K) :=
  (central_isPullback A L lam d hL).isoPullback.symm

@[reassoc]
theorem centralFibreIso_over :
    (centralFibreIso A L lam d hL).hom ≫ projToBase (coneGrade L lam d (r+1) K) =
      pullback.snd (projFamily A L lam d) (parameterPoint (0 : K)) :=
  (central_isPullback A L lam d hL).isoPullback_inv_snd

end Cutting.Degeneration

module

public import Cutting.Degeneration.RayEvaluation
public import Cutting.Degeneration.ConeGrading

/-!
# The graded map to the intrinsic cone algebra

Combine evaluation at zero with the monomial identification. The map is
surjective in every degree, and division by the parameter preserves degree.
These are precisely the two facts needed after homogeneous localisation.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [CommRing K] {r : ℕ}
    (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)
    (hL : Function.Injective L)

abbrev familyGrade := rayGrade (family A) L lam d (axis_linear _ _)

abbrev fibreGrade (t : K) := rayGrade (axis A t) L lam d (axis_linear A t)

theorem centralGraded (m : ℕ) (x : AddMonoidAlgebra K (labelCone L lam d (r+1))) :
    centralEquiv L lam d A hL x ∈ fibreGrade A L lam d 0 m ↔
      x ∈ coneGrade L lam d (r+1) K m :=
  (centralEquiv_mem_rayGrade_iff L lam d A hL m x).trans
    (mem_coneGrade L lam d (r+1) K m x).symm

def centralEval (hL : Function.Injective L) : familyGrade A L lam d →+*ᵍ coneGrade L lam d (r+1) K where
  toRingHom := (centralEquiv L lam d A hL).symm.toRingHom.comp
    (rayEval A 0 L lam d).toRingHom
  map_mem := by
    intro m x hx
    apply (centralGraded A L lam d hL m _).mp
    change centralEquiv L lam d A hL ((centralEquiv L lam d A hL).symm
      (rayEval A 0 L lam d x)) ∈ _
    rw [AlgEquiv.apply_symm_apply]
    exact (rayEval A 0 L lam d).map_mem hx

theorem centralEval_apply (x : ray (family A) L lam d (axis_linear _ _)) :
    centralEval A L lam d hL x =
      (centralEquiv L lam d A hL).symm (rayEval A 0 L lam d x) := rfl

theorem centralEval_scalar (p : Polynomial K) :
    centralEval A L lam d hL (algebraMap (Polynomial K)
      (ray (family A) L lam d (axis_linear _ _)) p) =
      algebraMap K _ (Polynomial.evalRingHom (0 : K) p) := by
  rw [centralEval_apply, rayEval_scalar, AlgEquiv.commutes]

theorem centralEval_surj (m : ℕ) (b : AddMonoidAlgebra K (labelCone L lam d (r+1)))
    (hb : b ∈ coneGrade L lam d (r+1) K m) :
    ∃ a, a ∈ familyGrade A L lam d m ∧ centralEval A L lam d hL a = b := by
  obtain ⟨a, ha, h⟩ := rayEval_surj A 0 L lam d hL m _ ((centralGraded A L lam d hL m b).mpr hb)
  exact ⟨a, ha, by rw [centralEval_apply, h, AlgEquiv.symm_apply_apply]⟩

theorem centralEval_ker (m : ℕ) (a : ray (family A) L lam d (axis_linear _ _))
    (ha : a ∈ familyGrade A L lam d m) (h : centralEval A L lam d hL a = 0) :
    ∃ b, b ∈ familyGrade A L lam d m ∧ a = (Polynomial.X : Polynomial K) • b := by
  rw [centralEval_apply, map_eq_zero_iff _ (centralEquiv L lam d A hL).symm.injective] at h
  simpa only [map_zero, sub_zero] using rayEval_ker A 0 L lam d hL m a ha h

end Cutting.Degeneration

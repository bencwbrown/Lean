module

public import Cutting.Degeneration.Cone
public import Mathlib.Algebra.MonoidAlgebra.Grading

/-!
# The intrinsic grading of the cone algebra

The grading is the first coordinate on the integral cone, independent
of the coefficients of the deformation and the choice of transverse basis.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {ι M : Type} [AddCommGroup M] (L : M →+ (ι → ℤ))
  (lam : ι → ℤ) (d : ℤ) (n : ℕ)

def coneDegree : labelCone L lam d n →+ ℕ where
  toFun a := a.val.1.toNat
  map_zero' := rfl
  map_add' := by
    intro a b
    change (a.val.1 + b.val.1).toNat = a.val.1.toNat + b.val.1.toNat
    have ha := ((mem_labelCone_halfspaces L lam d a.val).mp a.property).1
    have hb := ((mem_labelCone_halfspaces L lam d b.val).mp b.property).1
    omega

variable (K : Type) [CommRing K]

abbrev coneGrade : ℕ → Submodule K (AddMonoidAlgebra K (labelCone L lam d n)) :=
  AddMonoidAlgebra.gradeBy K (coneDegree L lam d n)

theorem mem_coneGrade (m : ℕ) (x : AddMonoidAlgebra K (labelCone L lam d n)) :
    x ∈ coneGrade L lam d n K m ↔ ∀ a, x.coeff a ≠ 0 → a.val.1.toNat = m := by
  change (∀ a, a ∈ x.coeff.support → a.val.1.toNat = m) ↔ _
  simp only [Finsupp.mem_support_iff]

theorem monomial_mem_coneGrade (p : labelCone L lam d n) :
    AddMonoidAlgebra.single p (1 : K) ∈ coneGrade L lam d n K p.val.1.toNat :=
  AddMonoidAlgebra.single_mem_gradeBy (coneDegree L lam d n) _ _

end Cutting.Degeneration

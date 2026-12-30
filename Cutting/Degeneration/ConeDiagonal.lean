module

public import Cutting.Degeneration.ConeChange
public import Cutting.Degeneration.UniversalCharacter
public import Cutting.Degeneration.TorusOrbit

/-!
# The universal diagonal action on the graded cone

Use the Laurent monomials of K[Λ] as the scalar multipliers. Changing
the coefficient ring evaluates these multipliers. This naturality lets
us compute compositions on the whole projective spectrum.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
namespace Cutting.Degeneration

variable {ι M : Type} [AddCommGroup M] (L : M →+ (ι → ℤ))
  (lam : ι → ℤ) (d n : ℕ)

abbrev torusLattice (M : Type) (n : ℕ) := M × (Fin n → ℤ)

abbrev coneModel (K : Type) [CommRing K] := Proj (coneGrade L lam d n K)

abbrev coneBase (K : Type) [CommRing K] := projToBase (coneGrade L lam d n K)

section Change

variable {K R : Type} [CommRing K] [CommRing R] (k : K →+* R)
  (χ : torusLattice M n →+ Additive Kˣ) (ψ : torusLattice M n →+ Additive Rˣ)

@[reassoc]
theorem torusAut_change (h : ∀ l, k ((χ l).toMul : K) = ((ψ l).toMul : R)) :
    coneProjMap L lam d n k ≫ (torusAut K L lam d n χ).hom =
      (torusAut R L lam d n ψ).hom ≫ coneProjMap L lam d n k := by
  let a := gradedOfEquiv _ _ (coneActionEquiv K L lam d n χ)
    (coneActionEquiv_graded K L lam d n χ)
  let b := gradedOfEquiv _ _ (coneActionEquiv R L lam d n ψ)
    (coneActionEquiv_graded R L lam d n ψ)
  have eq : (coneChange L lam d n k).comp a = b.comp (coneChange L lam d n k) := by
    apply GradedRingHom.ext
    intro x
    change coneChange L lam d n k (coneAction K L lam d n χ x) =
      coneAction R L lam d n ψ (coneChange L lam d n k x)
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single p c => rw [coneAction_single, coneChange_single, coneChange_single,
        coneAction_single, map_mul, h]
  unfold coneProjMap torusAut gradedProjIso
  dsimp only
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1

end Change

variable (K : Type) [CommRing K]

/-- The coaction in the presentation K[Λ][C] of the tensor product. -/
def coneCoaction : coneGrade L lam d n K →+*ᵍ
    coneGrade L lam d n (AddMonoidAlgebra K (torusLattice M n)) :=
  (coneAction _ L lam d n (universalChar K _)).toGradedRingHom.comp
    (coneChange L lam d n (algebraMap K (AddMonoidAlgebra K (torusLattice M n))))

theorem coneCoaction_single (p : labelCone L lam d n) (c : K) :
    coneCoaction L lam d n K (single p c) = single p (single p.val.2 c) := by
  change coneAction _ L lam d n (universalChar K (torusLattice M n))
    (coneChange L lam d n (algebraMap K _) (single p c)) = _
  rw [coneChange_single, coneAction_single, universalChar_apply]
  change single p (single 0 c * single p.val.2 (1 : K)) = _
  rw [single_mul_single, zero_add, mul_one]

end Cutting.Degeneration

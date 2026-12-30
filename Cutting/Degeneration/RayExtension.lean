module

public import Cutting.Degeneration.RayBaseChange
public import Cutting.Degeneration.RayGrading
public import Mathlib.RingTheory.GradedAlgebra.RingHom

/-!
# The graded map induced by extension of coefficients

The pair quotient changes its coefficients but preserves the tensor
degree of each tag. The resulting map of graded rings agrees with the
canonical inclusion into the tensor product under the base change
isomorphism.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open scoped TensorProduct

variable {ι M R S : Type} [Fintype ι] [AddCommGroup M] [CommRing R] [CommRing S]
  [Algebra R S] {n : ℕ} {F : ι → Coeff R n} {G : ι → Coeff S n}
  (hf : ∀ i, MvPolynomial.map (algebraMap R S) (F i) = G i)
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)
  (hF : ∀ i, (F i).IsHomogeneous 1) (hG : ∀ i, (G i).IsHomogeneous 1)

/-- Extend ground coefficients at every tensor degree. -/
def rayExtension : rayGrade F L lam d hF →+*ᵍ rayGrade G L lam d hG where
  toRingHom := (rayGroundHom hf L lam d hF hG).toRingHom
  map_mem := by
    rintro m x ⟨v, hv⟩
    refine ⟨pairGroundHom hf v, ?_⟩
    change AddMonoidAlgebra.mapAlgHom ℕ (pairGroundHom hf) x.val = _
    rw [hv, AddMonoidAlgebra.mapAlgHom_single]

@[simp] theorem rayExtension_scalar (r : R) :
    rayExtension hf L lam d hF hG (algebraMap R (ray F L lam d hF) r) =
      algebraMap S (ray G L lam d hG) (algebraMap R S r) :=
  ((rayGroundHom hf L lam d hF hG).commutes r).trans
    (IsScalarTower.algebraMap_apply R S _ r)

theorem rayExtension_tmul (hL : Function.Injective L) (x : ray F L lam d hF) :
    rayBaseChange hf L lam d hF hG hL (1 ⊗ₜ[R] x) = rayExtension hf L lam d hF hG x := by
  rw [rayBaseChange_tmul, one_smul]
  rfl

end Cutting.Degeneration

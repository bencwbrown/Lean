module

public import Cutting.Degeneration.RayGrading
public import Cutting.Degeneration.Punctured
public import Cutting.Degeneration.GradedProjIso
public import Cutting.Degeneration.SubalgebraProj

/-!
# Projective fibres at unit parameters

The rescaling of transverse coordinates fixes the degree tag. It therefore
induces an isomorphism on Proj. Checking the scalar maps on standard opens
shows that the isomorphism is over the coefficient ring.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration

section Subalgebras

variable {K P Q : Type} [CommRing K] [CommRing P] [CommRing Q]
  [Algebra K P] [Algebra K Q] (D : Subalgebra K P) (E : Subalgebra K Q)
  (𝒜 : ℕ → Submodule K D) (ℬ : ℕ → Submodule K E)
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

set_option maxHeartbeats 400000 in
/-- Keep the isomorphism and its compatibility with both structure maps together. -/
def subalgebraProjIso (e : D ≃ₐ[K] E) (he : ∀ m x, e x ∈ ℬ m ↔ x ∈ 𝒜 m) :
    {i : Proj ℬ ≅ Proj 𝒜 // i.hom ≫ subProj D 𝒜 = subProj E ℬ} :=
  ⟨gradedProjIso (K := K) (P := ↥D) (Q := ↥E) 𝒜 ℬ e he,
    gradedProjIso_over (K := K) (P := ↥D) (Q := ↥E) 𝒜 ℬ e he⟩

end Subalgebras

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [CommRing K] {r : ℕ}
  (A : ι → Fin r → K) (u : Kˣ) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

theorem puncturedRayEquiv_graded (m : ℕ) (x : ray (axis A 1) L lam d (axis_linear A 1)) :
    puncturedRayEquiv A u L lam d x ∈ rayGrade (axis A (u : K)) L lam d (axis_linear A _) m ↔
      x ∈ rayGrade (axis A 1) L lam d (axis_linear A 1) m := by
  rw [mem_rayGrade, mem_rayGrade, puncturedRayEquiv_apply]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(puncturedEquiv A u).symm v, ?_⟩
    apply (puncturedTaggedEquiv A u).injective
    rw [hv, puncturedTaggedEquiv_single, RingEquiv.apply_symm_apply]
  · rintro ⟨v, hv⟩
    exact ⟨puncturedEquiv A u v, by rw [hv, puncturedTaggedEquiv_single]⟩

set_option maxHeartbeats 400000 in
/-- Rescaling the transverse coordinates gives an isomorphism over Spec K. -/
def unitProjOver :=
  subalgebraProjIso (K := K) (P := Tagged (axis A 1)) (Q := Tagged (axis A (u : K)))
    (ray (axis A 1) L lam d (axis_linear A 1))
    (ray (axis A (u : K)) L lam d (axis_linear A _))
    (rayGrade (axis A 1) L lam d (axis_linear A 1))
    (rayGrade (axis A (u : K)) L lam d (axis_linear A _))
    (puncturedRayEquiv A u L lam d) (puncturedRayEquiv_graded A u L lam d)

/-- Projective identification of each unit fibre with the fibre at one. -/
def unitProjIso :
    Proj (rayGrade (axis A (u : K)) L lam d (axis_linear A _)) ≅
      Proj (rayGrade (axis A 1) L lam d (axis_linear A 1)) :=
  (unitProjOver A u L lam d).val

set_option maxHeartbeats 400000 in
theorem unitProjIso_over :
    (unitProjIso A u L lam d).hom ≫
      subProj (R := K) (T := Tagged (axis A 1)) (ray (axis A 1) L lam d (axis_linear A 1))
        (rayGrade (axis A 1) L lam d (axis_linear A 1)) =
      subProj (R := K) (T := Tagged (axis A (u : K))) (ray (axis A (u : K)) L lam d (axis_linear A _))
        (rayGrade (axis A (u : K)) L lam d (axis_linear A _)) :=
  (unitProjOver A u L lam d).property

end Cutting.Degeneration

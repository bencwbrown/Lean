module

public import Cutting.Degeneration.ChartQuotient
public import Cutting.Degeneration.RelativeProj

/-!
# Graded algebra equivalences induce isomorphisms on Proj

Checking the scalar maps on standard opens shows that the isomorphism
is over the coefficient ring.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration

section Equivalence

variable {K P Q : Type} [CommRing K] [CommRing P] [CommRing Q]
  [Algebra K P] [Algebra K Q] (𝒜 : ℕ → Submodule K P) (ℬ : ℕ → Submodule K Q)
  (e : P ≃ₐ[K] Q) (he : ∀ m x, e x ∈ ℬ m ↔ x ∈ 𝒜 m)

/-- The graded ring hom underlying an equivalence preserving homogeneous pieces. -/
def gradedOfEquiv : 𝒜 →+*ᵍ ℬ where
  toRingHom := e.toRingHom
  map_mem := fun {m x} hx => (he m x).mpr hx

include he in
theorem graded_symm (m : ℕ) (y : Q) : e.symm y ∈ 𝒜 m ↔ y ∈ ℬ m := by
  rw [← he, AlgEquiv.apply_symm_apply]

theorem gradedOfEquiv_onto : ontoGrades (gradedOfEquiv 𝒜 ℬ e he) := by
  intro i y hy
  exact ⟨e.symm y, (graded_symm 𝒜 ℬ e he i y).mpr hy, e.apply_symm_apply y⟩

variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

theorem proj_map_of_id (g : 𝒜 →+*ᵍ 𝒜)
    (hg : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    (hi : ∀ x, g x = x) :
    Proj.map g hg = 𝟙 (Proj 𝒜) := by
  have h : g = GradedRingHom.id 𝒜 := GradedRingHom.ext hi
  subst g
  exact Proj.map_id

/-- Proj reverses a graded algebra equivalence. -/
def gradedProjIso : Proj ℬ ≅ Proj 𝒜 where
  hom := Proj.map (gradedOfEquiv 𝒜 ℬ e he)
    (ontoGrades_irrelevant _ (gradedOfEquiv_onto 𝒜 ℬ e he))
  inv := Proj.map (gradedOfEquiv ℬ 𝒜 e.symm (graded_symm 𝒜 ℬ e he))
    (ontoGrades_irrelevant _ (gradedOfEquiv_onto ℬ 𝒜 e.symm (graded_symm 𝒜 ℬ e he)))
  hom_inv_id := by
    rw [← Proj.map_comp]
    exact proj_map_of_id _ _ _ e.apply_symm_apply
  inv_hom_id := by
    rw [← Proj.map_comp]
    exact proj_map_of_id _ _ _ e.symm_apply_apply

set_option backward.isDefEq.respectTransparency false in
theorem gradedProjIso_over :
    (gradedProjIso 𝒜 ℬ e he).hom ≫ projToBase 𝒜 = projToBase ℬ := by
  let g := gradedOfEquiv 𝒜 ℬ e he
  let hg := ontoGrades_irrelevant g (gradedOfEquiv_onto 𝒜 ℬ e he)
  change Proj.map g hg ≫ projToBase 𝒜 = _
  refine (Proj.mapAffineOpenCover g hg).openCover.hom_ext _ _ fun z => ?_
  let f := z.2.val
  have hf : f ∈ 𝒜 z.1.val := z.2.property
  change Proj.awayι ℬ (g f) (g.map_mem hf) z.1.property ≫ Proj.map g hg ≫ projToBase 𝒜 =
    Proj.awayι ℬ (g f) (g.map_mem hf) z.1.property ≫ projToBase ℬ
  rw [Proj.awayι_comp_map_assoc g hg _ f hf, awayι_projToBase, awayι_projToBase, ← Spec.map_comp]
  have h : CommRingCat.ofHom (chartScalars 𝒜 f) ≫
      CommRingCat.ofHom (HomogeneousLocalization.Away.map g f) =
      CommRingCat.ofHom (chartScalars ℬ (g f)) := by
    ext k
    exact congrArg HomogeneousLocalization.val (chart_commutes g (RingHom.id K) e.commutes f k)
  rw [h]

end Equivalence

end Cutting.Degeneration

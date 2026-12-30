module

public import Cutting.Degeneration.ConeGrading
public import Cutting.Degeneration.GradedProjIso
public import Cutting.Degeneration.ProjExtension
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# Changing the coefficients of the projective cone model

The cone and the degree map are independent of the coefficient ring.
Every change of coefficients induces a map on Proj. Over a field this
computes the pullback of schemes, including extension to the coordinate
ring of the torus.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open scoped TensorProduct
namespace Cutting.Degeneration

variable {ι M : Type} [AddCommGroup M] (L : M →+ (ι → ℤ))
  (lam : ι → ℤ) (d n : ℕ)

section Change

variable {K R S : Type} [CommRing K] [CommRing R] [CommRing S] (f : K →+* R)

/-- Change the coefficients while preserving the degree of every monomial. -/
def coneChange : coneGrade L lam d n K →+*ᵍ coneGrade L lam d n R where
  toRingHom := AddMonoidAlgebra.mapRingHom _ f
  map_mem := by
    intro m x hx
    rw [mem_coneGrade] at hx ⊢
    intro a ha
    apply hx
    intro h
    apply ha
    change (AddMonoidAlgebra.mapRingHom _ f x).coeff a = 0
    rw [coeff_mapRingHom, h, map_zero]

@[simp] theorem coneChange_single (p : labelCone L lam d n) (c : K) :
    coneChange L lam d n f (single p c) = single p (f c) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

theorem coneChange_scalar (c : K) :
    coneChange L lam d n f (algebraMap K _ c) =
      algebraMap R (AddMonoidAlgebra R (labelCone L lam d n)) (f c) :=
  coneChange_single L lam d n f 0 c

theorem coneChange_tmul (x : AddMonoidAlgebra K (labelCone L lam d n)) :
    letI := f.toAlgebra
    scalarTensorEquiv K R (1 ⊗ₜ[K] x) = coneChange L lam d n f x := by
  let _ := f.toAlgebra
  rw [scalarTensorEquiv_tmul, one_smul]
  rfl

theorem coneChange_irrelevant :
    HomogeneousIdeal.irrelevant (coneGrade L lam d n R) ≤
      (HomogeneousIdeal.irrelevant (coneGrade L lam d n K)).map (coneChange L lam d n f) := by
  let _ := f.toAlgebra
  exact baseChange_irrelevant (coneChange L lam d n f) (scalarTensorEquiv K R)
    (coneChange_tmul L lam d n f)

/-- The induced morphism on the projective cone model. -/
def coneProjMap : Proj (coneGrade L lam d n R) ⟶ Proj (coneGrade L lam d n K) :=
  Proj.map (coneChange L lam d n f) (coneChange_irrelevant L lam d n f)

set_option backward.isDefEq.respectTransparency false in
private theorem gradedMap_over {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra R B] {𝒜 : ℕ → Submodule K A} {ℬ : ℕ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (g : 𝒜 →+*ᵍ ℬ)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    (he : ∀ c, g (algebraMap K A c) = algebraMap R B (f c)) :
    Proj.map g hg ≫ projToBase 𝒜 = projToBase ℬ ≫ Spec.map (CommRingCat.ofHom f) := by
  refine (Proj.mapAffineOpenCover g hg).openCover.hom_ext _ _ fun z => ?_
  let a := z.2.val
  have ha : a ∈ 𝒜 z.1.val := z.2.property
  change Proj.awayι ℬ (g a) (g.map_mem ha) z.1.property ≫ Proj.map g hg ≫ projToBase 𝒜 =
    Proj.awayι ℬ (g a) (g.map_mem ha) z.1.property ≫ projToBase ℬ ≫ Spec.map (CommRingCat.ofHom f)
  rw [Proj.awayι_comp_map_assoc g hg _ a ha, awayι_projToBase, awayι_projToBase_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  ext c : 2
  exact chart_commutes g f he a c

@[reassoc]
theorem coneProjMap_over :
    coneProjMap L lam d n f ≫ projToBase (coneGrade L lam d n K) =
      projToBase (coneGrade L lam d n R) ≫ Spec.map (CommRingCat.ofHom f) :=
  gradedMap_over f (coneChange L lam d n f) (coneChange_irrelevant L lam d n f)
    (coneChange_scalar L lam d n f)

theorem coneProjMap_comp (g : R →+* S) :
    coneProjMap L lam d n (g.comp f) = coneProjMap L lam d n g ≫ coneProjMap L lam d n f := by
  unfold coneProjMap
  rw [← Proj.map_comp]
  have h : coneChange L lam d n (g.comp f) =
      (coneChange L lam d n g).comp (coneChange L lam d n f) := by
    apply GradedRingHom.ext
    intro x
    exact DFunLike.congr_fun (AddMonoidAlgebra.mapRingHom_comp g f) x
  congr 1

theorem coneProjMap_id (K : Type) [CommRing K] :
    coneProjMap L lam d n (RingHom.id K) = 𝟙 _ := by
  apply proj_map_of_id
  intro x
  exact DFunLike.congr_fun AddMonoidAlgebra.mapRingHom_id x

end Change

/-- Over a field the extension is flat, so the square is a scheme pullback. -/
theorem coneProjMap_isPullback {K R : Type} [Field K] [CommRing R] (f : K →+* R) :
    IsPullback (coneProjMap L lam d n f) (projToBase (coneGrade L lam d n R))
      (projToBase (coneGrade L lam d n K)) (Spec.map (CommRingCat.ofHom f)) := by
  let _ := f.toAlgebra
  exact proj_flat_baseChange (coneChange L lam d n f) (scalarTensorEquiv K R)
    (coneChange_tmul L lam d n f) (coneChange_scalar L lam d n f)

end Cutting.Degeneration

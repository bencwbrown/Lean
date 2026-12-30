module

public import Cutting.Degeneration.ConeNormal
public import Cutting.Degeneration.ConeGrading
public import Cutting.Degeneration.ProjDomain
public import Cutting.Degeneration.RelativeProj
public import Cutting.Degeneration.Interior
public import Cutting.Degeneration.TorusChart

/-!
# Normality and the dense torus of the polytope model

A strict lattice point in the cone picks a single affine open. All lattice
characters occur there, since we can move any exponent into the cone by
adding a sufficiently large multiple of that point.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace Cutting.Degeneration

/-- A dense open immersion over the field from the specified group algebra spectrum. -/
def HasDenseTorus {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K))
    (Λ : Type) [AddCommGroup Λ] : Prop :=
  ∃ j : Spec (CommRingCat.of (AddMonoidAlgebra K Λ)) ⟶ X,
    IsOpenImmersion j ∧ Dense (Set.range j) ∧
    j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (AddMonoidAlgebra K Λ)))

/-- Normality in local rings, also for non-closed points. -/
def NormalStalks (X : Scheme.{0}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

private theorem denseChart {K A Λ : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [AddCommGroup Λ] (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜] {m : ℕ} {f : A}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hn : f ≠ 0)
    (e : Away 𝒜 f ≃+* AddMonoidAlgebra K Λ)
    (he : ∀ k, e (chartScalars 𝒜 f k) = algebraMap K (AddMonoidAlgebra K Λ) k) :
    let j := Spec.map e.toCommRingCatIso.hom ≫ Proj.awayι 𝒜 f hf hm
    IsOpenImmersion j ∧ Dense (Set.range j) ∧
      j ≫ projToBase 𝒜 = Spec.map (CommRingCat.ofHom (algebraMap K (AddMonoidAlgebra K Λ))) := by
  let s := Spec.map e.toCommRingCatIso.hom
  change IsOpenImmersion (s ≫ Proj.awayι 𝒜 f hf hm) ∧ Dense (Set.range (s ≫ Proj.awayι 𝒜 f hf hm)) ∧
    (s ≫ Proj.awayι 𝒜 f hf hm) ≫ projToBase 𝒜 = _
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
    exact proj_dense_basicOpen 𝒜 hf hm hn
  · rw [Category.assoc, awayι_projToBase]
    unfold s
    rw [← Spec.map_comp]
    congr 1
    ext k : 2
    exact he k

variable {ι M : Type} [Fintype ι] [AddCommGroup M] (K : Type) [Field K]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d n : ℕ)

theorem coneProj_normal (hL : Function.Injective L) :
    NormalStalks (Proj (coneGrade L lam d n K)) := by
  let _ := labelCone_domain K L lam d n hL
  let _ := labelCone_normal K L lam d n hL
  exact fun x => ⟨projStalk_isDomain _ x, projStalk_isIntegrallyClosed _ x⟩

/-- The monomial chart map also makes sense after any extension of coefficients. -/
def torusι (R : Type) [CommRing R] (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d n : ℕ)
    (p : labelCone L lam d n) (hp : StrictLabel L lam d n p) :
    Spec (CommRingCat.of (AddMonoidAlgebra R (M × (Fin n → ℤ)))) ⟶ Proj (coneGrade L lam d n R) :=
  Spec.map (CommRingCat.ofHom (awayLiftHom (coneGrade L lam d n R)
    (torusMap L lam d n R) (torusMap_unit L lam d n R p))) ≫
    Proj.awayι _ _ (monomial_mem_coneGrade L lam d n R p) (by have := hp.1; omega)

set_option maxHeartbeats 700000 in
theorem torusι_spec (hL : Function.Injective L) (p : labelCone L lam d n) (hp : StrictLabel L lam d n p) :
    AlgebraicGeometry.IsIntegral (Proj (coneGrade L lam d n K)) ∧
    IsOpenImmersion (torusι K L lam d n p hp) ∧ Dense (Set.range (torusι K L lam d n p hp)) ∧
    torusι K L lam d n p hp ≫ projToBase (coneGrade L lam d n K) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AddMonoidAlgebra K (M × (Fin n → ℤ))))) := by
  let _ := labelCone_domain K L lam d n hL
  have hf := monomial_mem_coneGrade L lam d n K p
  have hm : 0 < p.val.1.toNat := by have := hp.1; omega
  have hn : AddMonoidAlgebra.single p (1 : K) ≠ 0 := AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
  let 𝒞 := coneGrade L lam d n K
  let alg := (chartScalars 𝒞 (AddMonoidAlgebra.single p 1)).toAlgebra
  let _ := alg.toSMul
  let e := torusChart K L lam d n 𝒞 (mem_coneGrade L lam d n K) p hp
  refine ⟨proj_integral 𝒞 hf hm hn, denseChart 𝒞 hf hm hn e.toRingEquiv ?_⟩
  exact fun k => awayLiftHom_scalar 𝒞 (torusMap L lam d n K) (torusMap_unit L lam d n K p) k

theorem coneProj_torus (hL : Function.Injective L) (hd : 0 < d) (T : Finset M) (c : M → ℝ)
    (h : ∀ i, 0 ≤ (lam i : ℝ) + ∑ x ∈ T, c x * (L x i : ℝ)) :
    AlgebraicGeometry.IsIntegral (Proj (coneGrade L lam d n K)) ∧
    HasDenseTorus (projToBase (coneGrade L lam d n K)) (M × (Fin n → ℤ)) := by
  obtain ⟨p, hp⟩ := strictLabel_exists L lam d n hd T c h
  obtain ⟨hi, hj⟩ := torusι_spec K L lam d n hL p hp
  exact ⟨hi, torusι K L lam d n p hp, hj⟩

end Cutting.Degeneration

module

public import Cutting.Degeneration.TorusOrbit
public import Cutting.Degeneration.ConeChange

/-!
# Changing coefficients on the dense torus chart

Forgetting the tensor degree commutes with a change of coefficients on
monomials. The same identity holds on degree-zero fractions, because the
denominator becomes a unit. Thus the torus chart is natural over rings.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization AddMonoidAlgebra
namespace Cutting.Degeneration

private theorem chart_lift_change {K R A B C D : Type} [CommRing K] [CommRing R]
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra R B] [Algebra K C] [Algebra R D]
    {𝒜 : ℕ → Submodule K A} {ℬ : ℕ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (g : 𝒜 →+*ᵍ ℬ) (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    (φ : A →ₐ[K] C) (ψ : B →ₐ[R] D) (u : C →+* D)
    (h : ∀ a, ψ (g a) = u (φ a)) {f : A} {f' : B} {m : ℕ}
    (hf : f ∈ 𝒜 m) (hf' : f' ∈ ℬ m) (hm : 0 < m) (he : g f = f')
    (hx : IsUnit (φ f)) (hy : IsUnit (ψ f')) :
    (Spec.map (CommRingCat.ofHom (awayLiftHom ℬ ψ hy)) ≫ Proj.awayι ℬ f' hf' hm) ≫
      Proj.map g hg = Spec.map (CommRingCat.ofHom u) ≫
      (Spec.map (CommRingCat.ofHom (awayLiftHom 𝒜 φ hx)) ≫ Proj.awayι 𝒜 f hf hm) := by
  subst f'
  have hc : CommRingCat.ofHom (Away.map g f) ≫ CommRingCat.ofHom (awayLiftHom ℬ ψ hy) =
      CommRingCat.ofHom (awayLiftHom 𝒜 φ hx) ≫ CommRingCat.ofHom u := by
    ext x : 2
    change awayLiftHom ℬ ψ hy (Away.map g f x) = u (awayLiftHom 𝒜 φ hx x)
    obtain ⟨r, a, ha, rfl⟩ := Away.mk_surjective _ hf x
    apply (hy.pow r).mul_right_cancel
    rw [Away.map_mk, awayLiftHom_mk, h, h, ← map_pow, ← map_mul, awayLiftHom_mk]
  rw [Category.assoc]
  erw [Proj.awayι_comp_map g hg hm f hf]
  rw [← Category.assoc,
    ← Spec.map_comp, hc, Spec.map_comp, Category.assoc]

variable {ι M : Type} [AddCommGroup M] {K R : Type} [CommRing K] [CommRing R]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d n : ℕ)

@[reassoc]
theorem torusι_over (K : Type) [CommRing K] (p : labelCone L lam d n)
    (hp : StrictLabel L lam d n p) :
    torusι K L lam d n p hp ≫ projToBase (coneGrade L lam d n K) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AddMonoidAlgebra K (M × (Fin n → ℤ))))) := by
  rw [torusι, Category.assoc, awayι_projToBase, ← Spec.map_comp]
  congr 1
  ext k : 2
  exact awayLiftHom_scalar (coneGrade L lam d n K) (torusMap L lam d n K)
    (torusMap_unit L lam d n K p) k

@[reassoc]
theorem torusι_change (f : K →+* R) (p : labelCone L lam d n) (hp : StrictLabel L lam d n p) :
    torusι R L lam d n p hp ≫ coneProjMap L lam d n f =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (M × (Fin n → ℤ)) f)) ≫
        torusι K L lam d n p hp := by
  have h (x : AddMonoidAlgebra K (labelCone L lam d n)) :
      torusMap L lam d n R (coneChange L lam d n f x) =
        AddMonoidAlgebra.mapRingHom _ f (torusMap L lam d n K x) := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | single a c => rw [coneChange_single, torusMap_single, torusMap_single, mapRingHom_single]
  exact chart_lift_change (coneChange L lam d n f) (coneChange_irrelevant L lam d n f)
    (torusMap L lam d n K) (torusMap L lam d n R) (AddMonoidAlgebra.mapRingHom _ f) h
    (monomial_mem_coneGrade L lam d n K p) (monomial_mem_coneGrade L lam d n R p)
    (by have := hp.1; omega) (by rw [coneChange_single, map_one])
    (torusMap_unit L lam d n K p) (torusMap_unit L lam d n R p)

end Cutting.Degeneration

module

public import Cutting.Degeneration.ToricModel
public import Cutting.Degeneration.GradedProjIso
public import Cutting.Degeneration.TorusTranslation

/-!
# Extending translations across the boundary

A point of the split torus multiplies every monomial by a scalar unit.
The resulting automorphism of Proj respects the base and restricts to
translation on the specified dense open. To compare the two chart maps
we have to allow a unit multiple of the defining monomial.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization AddMonoidAlgebra
namespace Cutting.Degeneration

private theorem lift_rescale {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
    (φ : A →ₐ[K] B) {f g u : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hg : g ∈ 𝒜 m) (hm : 0 < m)
    (hu : u ∈ 𝒜 0) (hx : g = f * u) (hf' : IsUnit (φ f)) (hg' : IsUnit (φ g)) :
    Spec.map (CommRingCat.ofHom (awayLiftHom 𝒜 φ hf')) ≫ Proj.awayι 𝒜 f hf hm =
    Spec.map (CommRingCat.ofHom (awayLiftHom 𝒜 φ hg')) ≫ Proj.awayι 𝒜 g hg hm := by
  have h : CommRingCat.ofHom (awayMap 𝒜 hu hx) ≫ CommRingCat.ofHom (awayLiftHom 𝒜 φ hg') =
      CommRingCat.ofHom (awayLiftHom 𝒜 φ hf') := by
    ext x : 2
    change awayLiftHom 𝒜 φ hg' (awayMap 𝒜 hu hx x) = awayLiftHom 𝒜 φ hf' x
    obtain ⟨r, a, ha, rfl⟩ := Away.mk_surjective _ hf x
    apply (hg'.pow r).mul_right_cancel
    rw [awayMap_mk, awayLiftHom_mk, hx, map_mul, map_pow, map_mul, mul_pow, ← mul_assoc,
      awayLiftHom_mk]
  rw [← h, Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]

section Actions

variable {ι M : Type} [AddCommGroup M] (K : Type) [CommRing K]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d n : ℕ)
  (χ ψ : (M × (Fin n → ℤ)) →+ Additive Kˣ)

theorem coneActionEquiv_graded (m : ℕ) (x : AddMonoidAlgebra K (labelCone L lam d n)) :
    coneActionEquiv K L lam d n χ x ∈ coneGrade L lam d n K m ↔ x ∈ coneGrade L lam d n K m := by
  refine ⟨fun hx => ?_, fun hx => (coneAction K L lam d n χ).map_mem hx⟩
  rw [← (coneActionEquiv K L lam d n χ).symm_apply_apply x]
  exact (coneAction K L lam d n (-χ)).map_mem hx

/-- The induced automorphism, over an arbitrary commutative coefficient ring. -/
def torusAut : Proj (coneGrade L lam d n K) ≅ Proj (coneGrade L lam d n K) :=
  gradedProjIso _ _ (coneActionEquiv K L lam d n χ) (coneActionEquiv_graded K L lam d n χ)

theorem torusAut_over :
    (torusAut K L lam d n χ).hom ≫ projToBase (coneGrade L lam d n K) =
      projToBase (coneGrade L lam d n K) :=
  gradedProjIso_over _ _ (coneActionEquiv K L lam d n χ) (coneActionEquiv_graded K L lam d n χ)

theorem torusAut_zero : (torusAut K L lam d n 0).hom = 𝟙 _ := by
  apply proj_map_of_id
  intro x
  change coneAction K L lam d n 0 x = x
  rw [coneAction_zero]
  rfl

theorem torusAut_add :
    (torusAut K L lam d n (χ + ψ)).hom =
      (torusAut K L lam d n χ).hom ≫ (torusAut K L lam d n ψ).hom := by
  unfold torusAut gradedProjIso
  dsimp only
  rw [← Proj.map_comp]
  have h : gradedOfEquiv _ _ (coneActionEquiv K L lam d n (χ + ψ))
      (coneActionEquiv_graded K L lam d n (χ + ψ)) =
      (gradedOfEquiv _ _ (coneActionEquiv K L lam d n χ) (coneActionEquiv_graded K L lam d n χ)).comp
        (gradedOfEquiv _ _ (coneActionEquiv K L lam d n ψ) (coneActionEquiv_graded K L lam d n ψ)) := by
    apply GradedRingHom.ext
    intro x
    change coneAction K L lam d n (χ + ψ) x = coneAction K L lam d n χ (coneAction K L lam d n ψ x)
    rw [coneAction_add, GradedAlgHom.comp_apply]
  congr 1

end Actions

section DenseOpen

variable {ι M : Type} [AddCommGroup M] (K : Type) [CommRing K]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d n : ℕ)
  (χ : (M × (Fin n → ℤ)) →+ Additive Kˣ)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of the torus intertwines each translation with its extension to Proj. -/
theorem torusι_action (p : labelCone L lam d n) (hp : StrictLabel L lam d n p) :
    torusι K L lam d n p hp ≫ (torusAut K L lam d n χ).hom =
      Spec.map (CommRingCat.ofHom (diagonalAction χ).toRingHom) ≫ torusι K L lam d n p hp := by
  let 𝒞 := coneGrade L lam d n K
  let g := gradedOfEquiv 𝒞 𝒞 (coneActionEquiv K L lam d n χ) (coneActionEquiv_graded K L lam d n χ)
  let hg := ontoGrades_irrelevant g (gradedOfEquiv_onto 𝒞 𝒞 (coneActionEquiv K L lam d n χ)
    (coneActionEquiv_graded K L lam d n χ))
  let f := single p (1 : K)
  let u := single (0 : labelCone L lam d n) ((χ p.val.2).toMul : K)
  have hu : u ∈ 𝒞 0 := cone_single_mem L lam d n K 𝒞 (mem_coneGrade L lam d n K) 0 _
  have hx : g f = f * u := by
    change coneAction K L lam d n χ (single p 1) = single p 1 * single 0 _
    rw [coneAction_single, single_mul_single, add_zero]
  let φ := torusMap L lam d n K
  have hf : f ∈ 𝒞 p.val.1.toNat := monomial_mem_coneGrade L lam d n K p
  have hm : 0 < p.val.1.toNat := by have := hp.1; omega
  have hf' : IsUnit (φ f) := torusMap_unit L lam d n K p
  have hg' : IsUnit (φ (g f)) := torusMap_action_unit K L lam d n χ p
  have e := lift_rescale 𝒞 φ hf (g.map_mem hf) hm hu hx hf' hg'
  have h : CommRingCat.ofHom (Away.map g f) ≫ CommRingCat.ofHom (awayLiftHom 𝒞 φ hg') =
      CommRingCat.ofHom (awayLiftHom 𝒞 φ hf') ≫ CommRingCat.ofHom (diagonalAction χ).toRingHom := by
    ext x : 2
    exact away_coneAction K L lam d n χ p x
  change (Spec.map (CommRingCat.ofHom (awayLiftHom 𝒞 φ hf')) ≫ Proj.awayι 𝒞 f hf hm) ≫
    Proj.map g hg = _ ≫ (Spec.map (CommRingCat.ofHom (awayLiftHom 𝒞 φ hf')) ≫ Proj.awayι 𝒞 f hf hm)
  rw [e, Category.assoc]
  erw [Proj.awayι_comp_map g hg hm f hf]
  rw [← Category.assoc, ← Spec.map_comp, h, Spec.map_comp, Category.assoc, ← e]

end DenseOpen

section Transport

variable {K : Type} [Field K] {Λ : Type} [AddCommGroup Λ] {X Y : Scheme.{0}}

/-- Translations by K-points of the specified torus extend to K-automorphisms. -/
def HasTorusTranslations (π : X ⟶ Spec (CommRingCat.of K))
    (Λ : Type) [AddCommGroup Λ] : Prop :=
  ∃ (j : Spec (CommRingCat.of (AddMonoidAlgebra K Λ)) ⟶ X)
    (a : (Λ →+ Additive Kˣ) → (X ≅ X)),
    IsOpenImmersion j ∧ Dense (Set.range j) ∧
    j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (AddMonoidAlgebra K Λ))) ∧
    (a 0).hom = 𝟙 X ∧ (∀ χ ψ, (a (χ + ψ)).hom = (a χ).hom ≫ (a ψ).hom) ∧
    (∀ χ, (a χ).hom ≫ π = π) ∧
    ∀ χ, j ≫ (a χ).hom = Spec.map (CommRingCat.ofHom (diagonalAction χ).toRingHom) ≫ j

theorem HasTorusTranslations.dense {π : X ⟶ Spec (CommRingCat.of K)}
    (h : HasTorusTranslations π Λ) : HasDenseTorus π Λ := by
  obtain ⟨j, _, hj, hd, hk, _⟩ := h
  exact ⟨j, hj, hd, hk⟩

theorem HasTorusTranslations.of_iso
    {π : X ⟶ Spec (CommRingCat.of K)} {ρ : Y ⟶ Spec (CommRingCat.of K)}
    (e : X ≅ Y) (he : e.hom ≫ ρ = π) (h : HasTorusTranslations ρ Λ) :
    HasTorusTranslations π Λ := by
  obtain ⟨j, a, hj, hd, hk, h0, ha, hb, hc⟩ := h
  refine ⟨j ≫ e.inv, fun χ => e ≪≫ a χ ≪≫ e.symm, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hs : Function.Surjective e.inv := fun x =>
      ⟨e.hom x, by rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl⟩
    exact hs.denseRange.comp (show DenseRange j from hd) e.inv.continuous
  · rw [← he, Category.assoc, e.inv_hom_id_assoc, hk]
  · simp [h0]
  · intro χ ψ
    simp [ha]
  · intro χ
    simp [← he, hb]
  · intro χ
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, e.inv_hom_id_assoc]
    rw [← Category.assoc, hc, Category.assoc]

theorem coneProj_translations {ι M : Type} [Fintype ι] [AddCommGroup M] (K : Type) [Field K]
    (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d n : ℕ)
    (hL : Function.Injective L) (hd : 0 < d) (T : Finset M) (c : M → ℝ)
    (h : ∀ i, 0 ≤ (lam i : ℝ) + ∑ x ∈ T, c x * (L x i : ℝ)) :
    AlgebraicGeometry.IsIntegral (Proj (coneGrade L lam d n K)) ∧
    HasTorusTranslations (projToBase (coneGrade L lam d n K)) (M × (Fin n → ℤ)) := by
  obtain ⟨p, hp⟩ := strictLabel_exists L lam d n hd T c h
  obtain ⟨hi, hj, hden, hk⟩ := torusι_spec K L lam d n hL p hp
  exact ⟨hi, torusι K L lam d n p hp, torusAut K L lam d n, hj, hden, hk,
    torusAut_zero K L lam d n, torusAut_add K L lam d n, torusAut_over K L lam d n,
    fun χ => torusι_action K L lam d n χ p hp⟩

end Transport

end Cutting.Degeneration

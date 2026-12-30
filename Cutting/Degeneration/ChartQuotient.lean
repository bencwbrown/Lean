module

public import Cutting.Degeneration.RelativeProj

/-!
# Specialisation on the standard opens

The graded map is assumed surjective in each degree, with kernel generated
by a scalar p. On the chart at f a numerator whose image vanishes may only
vanish after multiplication by a power of f. Clearing that power before
dividing by p gives the kernel assertion even on empty charts.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
namespace Cutting.Degeneration

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (g : 𝒜 →+*ᵍ ℬ)

def ontoGrades : Prop :=
  ∀ (i : ℕ) (b : B), b ∈ ℬ i → ∃ a, a ∈ 𝒜 i ∧ g a = b

theorem ontoGrades_irrelevant (hs : ontoGrades g) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro i hi b hb
  obtain ⟨a, ha, rfl⟩ := hs i b hb
  exact Ideal.mem_map_of_mem g.toRingHom (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi ha)

theorem chart_onto (hs : ontoGrades g) {f : A} {i : ℕ} (hf : f ∈ 𝒜 i) :
    Function.Surjective (Away.map g f) := by
  intro y
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (g.map_mem hf) y
  obtain ⟨a, ha, rfl⟩ := hs _ b hb
  exact ⟨Away.mk 𝒜 hf n a ha, Away.map_mk ..⟩

theorem chart_commutes (e : R →+* S) (he : ∀ r, g (algebraMap R A r) = algebraMap S B (e r))
    (f : A) (r : R) :
    Away.map g f (chartScalars 𝒜 f r) = chartScalars ℬ (g f) (e r) := by
  apply val_injective
  let u : Submonoid.powers (g f) := ⟨g 1, by rw [map_one]; exact one_mem _⟩
  have hu : u = 1 := Subtype.ext (map_one g)
  change Localization.mk (g (algebraMap R A r)) u =
    Localization.mk (algebraMap S B (e r)) (1 : Submonoid.powers (g f))
  rw [he, hu]

theorem chart_kernel (p : R)
    (hk : ∀ (i : ℕ) (a : A), a ∈ 𝒜 i → g a = 0 → ∃ b, b ∈ 𝒜 i ∧ a = p • b)
    {f : A} {i : ℕ} (hf : f ∈ 𝒜 i) (x : Away 𝒜 f) (hx : Away.map g f x = 0) :
    ∃ y, x = chartScalars 𝒜 f p * y := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf x
  rw [Away.map_mk, ext_iff_val, Away.val_mk, val_zero, Localization.mk_eq_mk'_apply,
    IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨⟨_, k, rfl⟩, h⟩ := hx
  have hz : g (f ^ k * a) = 0 := by rw [map_mul, map_pow]; exact h
  have hdeg : f ^ k * a ∈ 𝒜 ((k+n) • i) := by
    rw [add_smul]
    exact SetLike.mul_mem_graded (SetLike.pow_mem_graded k hf) ha
  obtain ⟨b, hb, he⟩ := hk _ _ hdeg hz
  refine ⟨Away.mk 𝒜 hf (k+n) b hb, ?_⟩
  rw [ext_iff_val, val_mul, val_chartScalars, Away.val_mk, Away.val_mk]
  change _ = Localization.mk (algebraMap R A p) (1 : Submonoid.powers f) * _
  rw [Localization.mk_mul, one_mul, ← Algebra.smul_def, ← he,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  change 1 * (f ^ (k+n) * a) = 1 * (f ^ n * (f ^ k * a))
  rw [add_comm k n, pow_add, mul_assoc]

end Cutting.Degeneration

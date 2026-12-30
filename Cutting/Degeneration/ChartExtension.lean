module

public import Cutting.Degeneration.ChartQuotient
public import Cutting.Degeneration.FlatPushout
public import Cutting.Degeneration.LocalizedTensor

/-!
# Flat base change on the affine charts of Proj

A chart consists of the degree-zero fractions in an ordinary localisation.
We use the inclusion of these fractions to check injectivity after
tensoring. For surjectivity it suffices that the new fractions are spanned
by the images of the old ones.
-/

@[expose] public noncomputable section

open CategoryTheory HomogeneousLocalization
open scoped TensorProduct
namespace Cutting.Degeneration

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- Regard the degree-zero fractions as a submodule of the localisation. -/
def chartLinearInclusion (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (f : A) :
    letI := (chartScalars 𝒜 f).toAlgebra
    Away 𝒜 f →ₗ[R] Localization.Away f :=
  letI := (chartScalars 𝒜 f).toAlgebra
  { toFun := fun x => x.val
    map_add' := val_add
    map_smul' := by
      intro r x
      change (chartScalars 𝒜 f r * x).val = r • x.val
      rw [val_mul, val_chartScalars, Algebra.smul_def] }

variable (g : 𝒜 →+*ᵍ ℬ)

theorem chart_map_val (f : A) (x : Away 𝒜 f) :
    Localization.awayMap g.toRingHom f x.val = (Away.map g f x).val := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  change Localization.awayMap g.toRingHom f (Localization.mk (c.num : A)
    (⟨c.den, c.den_mem⟩ : Submonoid.powers f)) = _
  unfold Localization.awayMap IsLocalization.Away.map
  rw [Localization.mk_eq_mk', IsLocalization.map_mk', ← Localization.mk_eq_mk']
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem chart_extension_pushout [Algebra R S] [Module.Flat R S]
    (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = g a)
    (hg : ∀ r, g (algebraMap R A r) = algebraMap S B (algebraMap R S r)) (f : A)
    (hs : letI := (chartScalars ℬ (g f)).toAlgebra
          ∀ x : Away ℬ (g f), x ∈ Submodule.span S (Set.range (Away.map g f))) :
    IsPushout (CommRingCat.ofHom (chartScalars 𝒜 f)) (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (Away.map g f)) (CommRingCat.ofHom (chartScalars ℬ (g f))) := by
  let _ := (chartScalars 𝒜 f).toAlgebra
  let _ := (chartScalars ℬ (g f)).toAlgebra
  refine flat_subalgebra_pushout (R := R) (S := S) (Away.map g f)
    (chart_commutes g (algebraMap R S) hg f) hs (chartLinearInclusion 𝒜 f)
    (val_injective _) (chartLinearInclusion ℬ (g f))
    (localizedTensorEquiv g.toRingHom e he f) ?_
  intro x
  exact (localizedTensorEquiv_tmul g.toRingHom e he f 1 x.val).trans
    ((one_smul S _).trans (chart_map_val g f x))

end Cutting.Degeneration

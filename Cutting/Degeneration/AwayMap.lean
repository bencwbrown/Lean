module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Evaluating a projective chart

For a graded algebra, forgetting the degree can identify elements from
different pieces. To embed a chart it suffices to separate elements
within each piece and to invert the element defining the chart.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open HomogeneousLocalization

variable {A B K : Type*} [CommRing A] [CommRing B] [CommRing K]
  [Algebra K A] [Algebra K B] (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
  (φ : A →ₐ[K] B) {f : A} (hu : IsUnit (φ f))

/-- Restrict the localisation map induced by φ to fractions of degree zero. -/
def awayLiftHom : Away 𝒜 f →+* B :=
  (IsLocalization.Away.lift (g := φ.toRingHom) f hu).comp
    (algebraMap (Away 𝒜 f) (Localization.Away f))

private theorem awayLiftHom_fraction (z : NumDenSameDeg 𝒜 (Submonoid.powers f)) :
    awayLiftHom 𝒜 φ hu (HomogeneousLocalization.mk z) * φ z.den = φ z.num := by
  have h := congrArg (IsLocalization.Away.lift (g := φ.toRingHom) f hu)
    (IsLocalization.mk'_spec_mk (Localization.Away f) (z.num : A) z.den z.den_mem)
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    ← Localization.mk_eq_mk'] at h
  exact h

/-- Evaluation on a homogeneous numerator, with the denominator cleared. -/
theorem awayLiftHom_mk {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • d)) :
    awayLiftHom 𝒜 φ hu (Away.mk 𝒜 hf n x hx) * (φ f) ^ n = φ x := by
  rw [← map_pow]
  exact awayLiftHom_fraction 𝒜 φ hu
    ⟨n • d, ⟨x, hx⟩, ⟨f ^ n, SetLike.pow_mem_graded n hf⟩, ⟨n, rfl⟩⟩

/-- The restriction agrees with the given scalar map. -/
theorem awayLiftHom_scalar (k : K) :
    awayLiftHom 𝒜 φ hu (fromZeroRingHom 𝒜 (Submonoid.powers f) (algebraMap K (𝒜 0) k)) =
      algebraMap K B k := by
  change IsLocalization.Away.lift (g := φ.toRingHom) f hu
    (algebraMap A (Localization.Away f) (algebraMap K A k)) = _
  rw [IsLocalization.Away.lift_eq]
  exact φ.commutes k

/-- If a homogeneous fraction maps to zero, its numerator maps to zero.
Injectivity on that single graded piece forces the numerator to vanish. -/
theorem awayLiftHom_injective (hi : ∀ m, Set.InjOn φ (𝒜 m : Set A)) :
    Function.Injective (awayLiftHom 𝒜 φ hu) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro z hz
  obtain ⟨u, rfl⟩ := mk_surjective z
  have h := awayLiftHom_fraction 𝒜 φ hu u
  rw [hz, zero_mul] at h
  apply mk_eq_zero_of_num
  exact Subtype.ext (hi u.deg u.num.property (Submodule.zero_mem (𝒜 u.deg))
    (h.symm.trans (map_zero φ).symm))

end Cutting.Degeneration

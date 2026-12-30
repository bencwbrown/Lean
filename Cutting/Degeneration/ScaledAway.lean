module

public import Cutting.Degeneration.Scaled
public import Cutting.Degeneration.RelativeProj

/-!
# Degree-rescaling maps on standard opens

Applying a map of degree N multiplies both degrees of a homogeneous
fraction by N. Conversely, a fraction with denominator F(f)^k has numerator
of degree (k deg f)N. Surjectivity in the indicated degrees thus gives a
surjection of chart rings, even when F is far from surjective on the
ambient algebras.
-/

@[expose] public noncomputable section

open HomogeneousLocalization
namespace Cutting.Degeneration.Scaled

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {N : ℕ} (F : Scaled 𝒜 ℬ N)

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
theorem powers_le (f : A) :
    Submonoid.powers f ≤ (Submonoid.powers (F.hom f)).comap F.hom.toRingHom := by
  rintro _ ⟨k, rfl⟩
  exact ⟨k, (map_pow F.hom f k).symm⟩

/-- The image of a homogeneous fraction, using any fixed representative. -/
def awayFn (f : A) (z : Away 𝒜 f) : Away ℬ (F.hom f) :=
  HomogeneousLocalization.mk ⟨z.deg * N, ⟨F.hom z.num, F.mem z.num_mem_deg⟩,
    ⟨F.hom z.den, F.mem z.den_mem_deg⟩, F.powers_le f z.den_mem⟩

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- In the ordinary localization the result is the usual map on fractions. -/
theorem awayFn_val (f : A) (z : Away 𝒜 f) :
    (F.awayFn f z).val =
      IsLocalization.map (Localization.Away (F.hom f)) F.hom.toRingHom (F.powers_le f) z.val := by
  rw [awayFn, val_mk, eq_num_div_den z, Localization.mk_eq_mk', Localization.mk_eq_mk',
    IsLocalization.map_mk']
  rfl

/-- The map on degree-zero localizations. -/
def away (f : A) : Away 𝒜 f →+* Away ℬ (F.hom f) where
  toFun := F.awayFn f
  map_one' := by rw [ext_iff_val, awayFn_val, val_one, val_one, map_one]
  map_zero' := by rw [ext_iff_val, awayFn_val, val_zero, val_zero, map_zero]
  map_add' x y := by
    rw [ext_iff_val, awayFn_val, val_add, map_add, val_add, awayFn_val, awayFn_val]
  map_mul' x y := by
    rw [ext_iff_val, awayFn_val, val_mul, map_mul, val_mul, awayFn_val, awayFn_val]

theorem away_val (f : A) (z : Away 𝒜 f) :
    (F.away f z).val =
      IsLocalization.map (Localization.Away (F.hom f)) F.hom.toRingHom (F.powers_le f) z.val :=
  F.awayFn_val f z

theorem away_scalar (f : A) (r : R) :
    F.away f (chartScalars 𝒜 f r) = chartScalars ℬ (F.hom f) r := by
  rw [ext_iff_val, away_val]
  change IsLocalization.map _ F.hom.toRingHom (F.powers_le f)
    (algebraMap A (Localization.Away f) (algebraMap R A r)) =
      algebraMap B (Localization.Away (F.hom f)) (algebraMap R B r)
  rw [IsLocalization.map_eq]
  exact congrArg _ (F.hom.commutes r)

variable {f g x : A} {m n : ℕ}

theorem away_mk (hf : f ∈ 𝒜 m) (k : ℕ) (a : A) (ha : a ∈ 𝒜 (k • m)) :
    F.away f (Away.mk 𝒜 hf k a ha) =
      Away.mk ℬ (F.mem hf) k (F.hom a) (by
        rw [smul_eq_mul, ← mul_assoc]; exact F.mem ha) := by
  rw [ext_iff_val, away_val, Away.val_mk, Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.map_mk', ← Localization.mk_eq_mk']
  congr 1
  exact Subtype.ext (map_pow F.hom f k)

theorem away_surjective (hf : f ∈ 𝒜 m) : Function.Surjective (F.away f) := by
  intro y
  obtain ⟨k, b, hb, rfl⟩ := Away.mk_surjective ℬ (F.mem hf) y
  have hb' : b ∈ ℬ ((k • m) * N) := by
    rw [smul_eq_mul, mul_assoc]
    exact hb
  obtain ⟨a, ha, rfl⟩ := F.onto _ b hb'
  exact ⟨Away.mk 𝒜 hf k a ha, F.away_mk hf k a ha⟩

theorem away_injective (hf : f ∈ 𝒜 m) (hinj : Function.Injective F.hom) :
    Function.Injective (F.away f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf y
  rw [away_mk, ext_iff_val, Away.val_mk, val_zero, Localization.mk_eq_mk'_apply,
    IsLocalization.mk'_eq_zero_iff] at hy
  obtain ⟨⟨_, t, rfl⟩, ht⟩ := hy
  rw [ext_iff_val, Away.val_mk, val_zero, Localization.mk_eq_mk'_apply,
    IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨f ^ t, t, rfl⟩, ?_⟩
  apply hinj
  rw [map_mul, map_zero]
  change F.hom (f ^ t) * F.hom a = 0
  rw [map_pow]
  exact ht

/-- The chart maps agree on the overlap indexed by x = f g. -/
theorem away_compat (hf : f ∈ 𝒜 m) (hg : g ∈ 𝒜 n) (hx : x = f * g) (z : Away 𝒜 f) :
    F.away x (awayMap 𝒜 hg hx z) =
      awayMap ℬ (F.mem hg) (show F.hom x = F.hom f * F.hom g by rw [hx, map_mul])
        (F.away f z) := by
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
  rw [awayMap_mk, away_mk, away_mk, awayMap_mk, ext_iff_val, Away.val_mk, Away.val_mk,
    map_mul, map_pow]

end Cutting.Degeneration.Scaled

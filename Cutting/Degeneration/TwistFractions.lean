module

public import Cutting.Degeneration.TwistForms

/-!
# Homogeneous fractions representing twisted sections

Each chart coordinate is a degree-zero homogeneous fraction. In a domain
all charts given by nonzero forms contain the zero ideal. Evaluating the
transition relation there lets us clear all denominators in the ring.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace Cutting.Degeneration.Twist

set_option backward.isDefEq.respectTransparency false

variable {R A I : Type} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {N : ℕ}
  (f : I → 𝒜 N) (m : ℕ)

/-- On a standard open we may take a power of its defining form as denominator. -/
theorem chart_fraction (b : 𝒜 N) (hn : 0 < N)
    (t : Γ(Proj 𝒜, Proj.basicOpen 𝒜 b.val)) :
    ∃ (k : ℕ) (a : 𝒜 (k * N)), t = ratio a (power b k) (le_den b k) := by
  obtain ⟨y, rfl⟩ := (Proj.basicOpenIsoAway 𝒜 b.val b.property hn).commRingCatIsoToRingEquiv.surjective t
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 b.property y
  exact ⟨k, ⟨a, ha⟩, rfl⟩

variable [IsDomain A]

private theorem clear_overlap {U : (Proj 𝒜).Opens} (x : U) (b c : 𝒜 N)
    (hb : U ≤ Proj.basicOpen 𝒜 b.val) (hc : U ≤ Proj.basicOpen 𝒜 c.val)
    {k l : ℕ} (a : 𝒜 (k * N)) (e : 𝒜 (l * N))
    (he : ratio a (power b k) (hb.trans (le_den b k)) * ratio b c hc ^ m =
      ratio e (power c l) (hc.trans (le_den c l))) :
    a.val * b.val ^ m * c.val ^ l = e.val * c.val ^ m * b.val ^ k := by
  let P := x.val.asHomogeneousIdeal.toIdeal
  have : P.IsPrime := x.val.isPrime
  have eq := congrArg (fun s : Γ(Proj 𝒜, U) => (s.val x).val) he
  dsimp only at eq
  erw [Proj.mul_apply, val_mul, Proj.pow_apply, val_pow] at eq
  change Localization.mk a.val (⟨b.val ^ k, (hb.trans (le_den b k)) x.property⟩ :
      P.primeCompl) * Localization.mk b.val ⟨c.val, hc x.property⟩ ^ m =
    Localization.mk e.val ⟨c.val ^ l, (hc.trans (le_den c l)) x.property⟩ at eq
  rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_iff_eq',
    (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors).eq_iff] at eq
  change a.val * b.val ^ m * c.val ^ l = e.val * (b.val ^ k * c.val ^ m) at eq
  rw [eq, mul_comm (b.val ^ k), ← mul_assoc]

/-- Every global section gives homogeneous chart fractions. Their overlap
relations hold after cross multiplication in the original graded ring. -/
theorem fractions_compatible (hn : 0 < N) (hf : ∀ i, (f i).val ≠ 0) (s : sections f m ⊤) :
    ∃ (k : I → ℕ) (a : ∀ i, 𝒜 (k i * N)),
      (∀ i, onOpen s.val i (chart f i) le_top le_rfl =
        ratio (a i) (power (f i) (k i)) (le_den (f i) (k i))) ∧
      (∀ i j, (a i).val * (f i).val ^ m * (f j).val ^ k j =
        (a j).val * (f j).val ^ m * (f i).val ^ k i) := by
  choose k a ha using fun i =>
    chart_fraction (f i) hn (onOpen s.val i (chart f i) le_top le_rfl)
  refine ⟨k, a, ha, fun i j => ?_⟩
  have hn' (t : I) : (f t).val ∉ (⊥ : HomogeneousIdeal 𝒜) := by
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot]
    exact hf t
  let x : ProjectiveSpectrum 𝒜 :=
    ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance,
      fun h => hn' i (h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hn (f i).property))⟩
  let U := chart f i ⊓ chart f j
  let y : U := ⟨x, hn' i, hn' j⟩
  apply clear_overlap m y (f i) (f j) inf_le_left inf_le_right (a i) (a j)
  have h := s.property.2 i j U le_top inf_le_left inf_le_right
  rw [← s.property.1 i (chart f i) le_top le_rfl U inf_le_left,
      ← s.property.1 j (chart f j) le_top le_rfl U inf_le_right,
      ha, ha] at h
  exact h

end Cutting.Degeneration.Twist

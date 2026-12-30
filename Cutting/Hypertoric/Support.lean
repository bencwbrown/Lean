module

public import Cutting.Hypertoric.Degree
public import Cutting.Hypertoric.Multiplicity
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Finiteness of the residual support (Part II, Theorem 6.1)

If two distinct weights have comparable evaluations, their difference gives
a ray in the distinguished base region. Boundedness rules this out. Now on a
slack sublevel, adding d to every evaluation gives a tuple of natural numbers.
Dickson's lemma rules out an infinite family of pairwise incomparable tuples.
This lattice argument also works at a critical or zero level.
-/

@[expose] public section

namespace Cutting.Hypertoric

variable {X ι κ : Type*}

/-- A ray contained in a bounded interval has zero slope. -/
private theorem slope_zero {p v B : ℝ} (h : ∀ t : ℝ, 0 ≤ t → |p + t * v| ≤ B) :
    v = 0 := by
  by_contra hv
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0 le_rfl)
  let t := (B + |p| + 1) / |v|
  have ht : 0 ≤ t := div_nonneg
    (add_nonneg (add_nonneg hB (abs_nonneg _)) zero_le_one) (abs_nonneg _)
  have hle := (abs_sub (p + t * v) p).trans (add_le_add_left (h t ht) |p|)
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht, show t * |v| = B + |p| + 1 from
    div_mul_cancel₀ _ (abs_ne_zero.mpr hv)] at hle
  exact (lt_add_one _).not_ge hle

/-- The bounded-region hypothesis of Part II, §2.3, implies incomparability.
The chosen point of the real base region need not be an integral weight. -/
theorem incomparable_of_bounded_region (ℓ : X → ι → ℤ)
    (lift : X → κ → ℝ) (hinj : Function.Injective lift)
    (A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (c : ι → ℝ)
    (hℓ : ∀ x i, (ℓ x i : ℝ) = A (lift x) i + c i)
    (hne : ∃ p, ∀ i, 0 ≤ A p i + c i)
    (hbox : ∃ B : ℝ, ∀ p, (∀ i, 0 ≤ A p i + c i) → ∀ j, |p j| ≤ B) :
    ∀ x y, (∀ i, ℓ x i ≤ ℓ y i) → x = y := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨B, hB⟩ := hbox
  intro x y hxy
  have hdir (i : ι) : 0 ≤ A (lift y) i - A (lift x) i := by
    have hi : (ℓ x i : ℝ) ≤ (ℓ y i : ℝ) := Int.cast_le.mpr (hxy i)
    rw [hℓ, hℓ, add_le_add_iff_right] at hi
    exact sub_nonneg.mpr hi
  apply hinj
  funext j
  symm
  apply sub_eq_zero.mp
  apply slope_zero (p := p j) (B := B)
  intro t ht
  have hray (i : ι) : 0 ≤ A (p + t • (lift y - lift x)) i + c i := by
    rw [map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, add_right_comm]
    exact add_nonneg (hp i) (mul_nonneg ht (hdir i))
  exact hB _ hray j

variable [Fintype ι]

/-- Dickson's lemma applied to the shifted evaluations. -/
theorem finite_slack_sublevel (ℓ : X → ι → ℤ)
    (h : ∀ x y, (∀ i, ℓ x i ≤ ℓ y i) → x = y) (d : ℕ) :
    {x | slack (ℓ x) ≤ d}.Finite := by
  by_contra! hinf
  let f := hinf.natEmbedding _
  have hterm (n : ℕ) (i : ι) : (-ℓ (f n) i).toNat ≤ d := by
    have hi : (-ℓ (f n) i).toNat ≤ slack (ℓ (f n)) :=
      Finset.single_le_sum_of_canonicallyOrdered
        (f := fun j => (-ℓ (f n) j).toNat) (Finset.mem_univ i)
    exact hi.trans (f n).property
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le
    (fun k i => (ℓ (f k) i + d).toNat)
  apply hmn.ne
  apply f.injective
  apply Subtype.ext
  apply h
  intro i
  have hi : (ℓ (f m) i + d).toNat ≤ (ℓ (f n) i + d).toNat := hle i
  have hm := hterm m i
  have hn := hterm n i
  omega

/-- The count in (39) is nonzero at every weight on or below the slack threshold. -/
theorem support_card_basisIndex (ℓ : X → ι → ℤ) (n d : ℕ) :
    Function.support (fun x => Nat.card (BasisIndex n (slack (ℓ x)) d)) =
      {x | slack (ℓ x) ≤ d} := by
  ext x
  change Nat.card (BasisIndex n (slack (ℓ x)) d) ≠ 0 ↔ slack (ℓ x) ≤ d
  rw [card_basisIndex]
  split
  · next hx => exact iff_of_true (Nat.choose_ne_zero (Nat.le_add_left _ _)) hx
  · next hx => exact iff_of_false (fun hn => hn rfl) hx

end Cutting.Hypertoric

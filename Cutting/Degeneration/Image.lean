module

public import Cutting.Degeneration.Radial
import Mathlib.Tactic.Linarith

/-!
# Realising every central moment value

Theorem 3.1. We construct actual complex coordinates with the prescribed
moments and products. The construction includes the faces of the simplex
and the values at which one or more affine forms vanish.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric

private theorem root_normSq {t : ℝ} (ht : 0 ≤ t) :
    Complex.normSq (radialSqrt t : ℂ) = t := by
  rw [Complex.normSq_ofReal, ← sq, radialSqrt_sq ht]

private theorem root_moment {h : ℝ} (hh : 0 ≤ h) :
    coordMoment (radialSqrt (2 * h) : ℂ) = h := by
  rw [coordMoment, root_normSq (mul_nonneg zero_le_two hh)]
  ring

/-- To realise a complex product, take z real and nonnegative and put
the phase in w. If z must vanish, the product is already zero. -/
theorem central_pair_exists (l : ℝ) (p : ℂ) :
    ∃ z w : ℂ, coordMoment z - coordMoment w = l ∧ z * w = p := by
  let r := radialSqrt (l ^ 2 + Complex.normSq p)
  have hs : r ^ 2 = l ^ 2 + Complex.normSq p :=
    radialSqrt_sq (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
  have hr : |l| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) (radialSqrt_nonneg _)).mp
    rw [sq_abs, hs]
    exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
  have hz : 0 ≤ r + l := by linarith [(neg_le_abs l).trans hr]
  have hw : 0 ≤ r - l := sub_nonneg.mpr ((le_abs_self l).trans hr)
  have hp : Complex.normSq p = (r - l) * (r + l) := by nlinarith only [hs]
  let z : ℂ := radialSqrt (r + l)
  have hzn : Complex.normSq z = r + l := root_normSq hz
  by_cases he : r + l = 0
  · have hp0 := Complex.normSq_eq_zero.mp (show Complex.normSq p = 0 by rw [hp, he, mul_zero])
    refine ⟨0, radialSqrt (r - l), ?_, by rw [zero_mul, hp0]⟩
    rw [coordMoment_zero, coordMoment, root_normSq hw]
    linarith
  · have hn : z ≠ 0 := fun h => he (hzn.symm.trans (Complex.normSq_eq_zero.mpr h))
    refine ⟨z, p / z, ?_, mul_div_cancel₀ p hn⟩
    rw [coordMoment, coordMoment, Complex.normSq_div, hzn, hp, mul_div_cancel_right₀ _ he]
    ring

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]

/-- The central moment image at any fixed residual value is exactly
the closed simplex with budget equal to the cut level less the slack. -/
theorem central_image_iff (ℓ : ι → ℝ) {c : ι → ℂ} (hc : ∀ i, c i ≠ 0)
    (d h : ℝ) (k : κ → ℝ) :
    (∃ (z w : ι → ℂ) (q y : ℂ) (U : κ → ℂ),
      (∀ i, coordMoment (z i) - coordMoment (w i) = ℓ i) ∧
      (∀ i, z i * w i = c i * q) ∧
      (∑ i, coordMoment (w i)) + coordMoment y + (∑ j, coordMoment (U j)) = d ∧
      coordMoment y = h ∧ (∀ j, coordMoment (U j) = k j)) ↔
    0 ≤ h ∧ (∀ j, 0 ≤ k j) ∧ h + ∑ j, k j ≤ d - realSlack ℓ := by
  constructor
  · rintro ⟨z, w, q, y, U, hm, _, hcut, rfl, hk⟩
    have hs := realSlack_le_sum (a := fun i => coordMoment (z i))
      (b := fun i => coordMoment (w i)) (fun _ => coordMoment_nonneg _)
      (fun _ => coordMoment_nonneg _)
    rw [funext hm] at hs
    rw [← funext hk]
    exact ⟨coordMoment_nonneg _, fun _ => coordMoment_nonneg _, by linarith⟩
  · rintro ⟨hh, hk, hb⟩
    obtain ⟨t, ⟨ht, he⟩, _⟩ := (central_cut_iff ℓ hc h d k).mpr hb
    let q : ℂ := radialSqrt t
    obtain ⟨z, hz⟩ := Classical.axiomOfChoice fun i => central_pair_exists (ℓ i) (c i * q)
    obtain ⟨w, hw⟩ := Classical.axiomOfChoice hz
    have hm := fun i => (hw i).1
    have hp := fun i => (hw i).2
    refine ⟨z, w, q, radialSqrt (2 * h), fun j => radialSqrt (2 * k j), hm, hp, ?_,
      root_moment hh, fun j => root_moment (hk j)⟩
    rw [← centralMoment_eq hm hp, show Complex.normSq q = t from root_normSq ht,
      root_moment hh, Finset.sum_congr rfl (fun j _ => root_moment (hk j))]
    exact he

end Cutting.Degeneration

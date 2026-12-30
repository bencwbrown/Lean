module

public import Cutting.Hypertoric.RealSlack
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# The regular charts and the stabiliser computation

Section 3, Theorem 3.1. Work over a fixed residual value, writing `ℓ i`
for its affine evaluations. The two real numbers in each pair are the
half squared moduli in the period-one convention. No regularity of a
flow is used here. These are the pointwise statements needed to use
the same coordinate charts all the way to the central fibre.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric

/-- A single coordinate contributes half its squared modulus to the moment. -/
def coordMoment (z : ℂ) : ℝ := Complex.normSq z / 2

@[simp] theorem coordMoment_zero : coordMoment 0 = 0 := by
  simp [coordMoment]

theorem coordMoment_nonneg (z : ℂ) : 0 ≤ coordMoment z :=
  div_nonneg (Complex.normSq_nonneg z) zero_le_two

/-- The change from the coordinates of the axis family to the ambient
coordinates used for transport. No division by `τ` or `1 - τ` occurs. -/
theorem axis_coordinate_iff (τ v U : ℂ) :
    (1 - τ) * v = τ * U ↔ ∃! s : ℂ, v = τ * s ∧ U = (1 - τ) * s := by
  have recover (s : ℂ) (hs : v = τ * s ∧ U = (1 - τ) * s) : s = v + U := by
    rw [hs.1, hs.2]
    ring
  constructor
  · intro h
    refine ⟨v + U, ⟨?_, ?_⟩, recover⟩
    · rw [mul_add, ← h]
      ring
    · rw [mul_add, h]
      ring
  · rintro ⟨s, ⟨rfl, rfl⟩, _⟩
    ring

/-- The sign of the affine form gives a uniform lower bound on the
chosen entry and solves for its partner, even if the product is zero. -/
theorem regular_pair_chart {z w p : ℂ} {l : ℝ}
    (hm : coordMoment z - coordMoment w = l) (hp : z * w = p) (hl : l ≠ 0) :
    (0 < l ∧ 2 * l ≤ Complex.normSq z ∧ z ≠ 0 ∧ w = p / z) ∨
    (l < 0 ∧ -2 * l ≤ Complex.normSq w ∧ w ≠ 0 ∧ z = p / w) := by
  unfold coordMoment at hm
  rcases lt_or_gt_of_ne hl with h | h
  · have hw : -2 * l ≤ Complex.normSq w := by linarith [Complex.normSq_nonneg z]
    have hw' : w ≠ 0 := Complex.normSq_pos.mp (by linarith)
    exact Or.inr ⟨h, hw, hw', (eq_div_iff hw').mpr hp⟩
  · have hz : 2 * l ≤ Complex.normSq z := by linarith [Complex.normSq_nonneg w]
    have hz' : z ≠ 0 := Complex.normSq_pos.mp (by linarith)
    exact Or.inl ⟨h, hz, hz', (eq_div_iff hz').mpr ((mul_comm w z).trans hp)⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A level with strict slack inequality, away from every arrangement wall. -/
def RegularLevel (ℓ : ι → ℝ) (d : ℝ) : Prop :=
  realSlack ℓ < d ∧ ∀ i, ℓ i ≠ 0

/-- The moment equations alone force trivial stabiliser on the regular
level, in every member of the family. We write the second stabiliser
equation as `γ * w i = t i * w i` to avoid inverse coordinates. -/
theorem regular_stabiliser {ℓ : ι → ℝ} {d : ℝ} {z w t : ι → ℂ} {U : κ → ℂ}
    {γ y : ℂ} (hreg : RegularLevel ℓ d)
    (hm : ∀ i, coordMoment (z i) - coordMoment (w i) = ℓ i)
    (hcut : (∑ i, coordMoment (w i)) + coordMoment y + (∑ j, coordMoment (U j)) = d)
    (hz : ∀ i, t i * z i = z i) (hw : ∀ i, γ * w i = t i * w i)
    (hy : γ * y = y) (hU : ∀ j, γ * U j = U j) :
    γ = 1 ∧ ∀ i, t i = 1 := by
  have fixed {u a : ℂ} (h : a * u = u) (hu : u ≠ 0) : a = 1 :=
    mul_right_cancel₀ hu (h.trans (one_mul _).symm)
  have hg : γ = 1 := by
    by_contra hne
    have hy0 : y = 0 := by
      by_contra h
      exact hne (fixed hy h)
    have hU0 (j : κ) : U j = 0 := by
      by_contra h
      exact hne (fixed (hU j) h)
    have hpairs (i : ι) : coordMoment (z i) = 0 ∨ coordMoment (w i) = 0 := by
      by_cases hzi : z i = 0
      · exact Or.inl (by rw [hzi, coordMoment_zero])
      have hti := fixed (hz i) hzi
      have hwi : w i = 0 := by
        by_contra h
        exact hne (fixed (by rw [hw i, hti, one_mul]) h)
      exact Or.inr (by rw [hwi, coordMoment_zero])
    have hsl := (realSlack_eq_sum_iff (a := fun i => coordMoment (z i))
      (b := fun i => coordMoment (w i)) (fun _ => coordMoment_nonneg _)
      (fun _ => coordMoment_nonneg _)).mpr hpairs
    rw [funext hm] at hsl
    exact hreg.1.ne (hsl.trans (by simpa [hy0, hU0] using hcut))
  refine ⟨hg, fun i => ?_⟩
  rcases regular_pair_chart (hm i) rfl (hreg.2 i) with h | h
  · exact fixed (hz i) h.2.2.1
  · exact fixed ((hw i).symm.trans (by rw [hg, one_mul])) h.2.2.1

end Cutting.Degeneration

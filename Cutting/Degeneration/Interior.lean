module

public import Cutting.Degeneration.TorusCoordinates
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# An interior monomial from a real point

A real point of the uncut region is given as a finite linear combination
of lattice vectors. Rounding the coefficients after dilation costs a
bounded amount in each defining inequality, independently of the dilation.
At a positive cut level we can therefore reserve one unit for each
retained exponent and still have strict slack in the budget.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

private theorem floor_mul_error (t a : ℝ) :
    t * a ≤ (⌊t⌋ : ℝ) * a + |a| := by
  have he : (t - (⌊t⌋ : ℝ)) * a ≤ |a| := calc
    _ ≤ (t - (⌊t⌋ : ℝ)) * |a| :=
      mul_le_mul_of_nonneg_left (le_abs_self a) (sub_nonneg.mpr (Int.floor_le t))
    _ ≤ |a| := mul_le_of_le_one_left (abs_nonneg a) (by linarith [Int.lt_floor_add_one t])
  linarith only [he]

variable {ι M : Type} [AddCommGroup M]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ)

private theorem rounded_weight_bound (T : Finset M) (c : M → ℝ) (m : ℤ) (hm : 0 ≤ m)
    (i : ι) (h : 0 ≤ (lam i : ℝ) + ∑ x ∈ T, c x * (L x i : ℝ)) :
    -(∑ x ∈ T, |L x i|) ≤
      labelWeight L lam m (∑ x ∈ T, ⌊(m : ℝ) * c x⌋ • x) i := by
  have hb := mul_nonneg (Int.cast_nonneg hm : (0 : ℝ) ≤ m) h
  rw [mul_add, Finset.mul_sum] at hb
  have he : (∑ x ∈ T, (m : ℝ) * (c x * (L x i : ℝ))) ≤
      (∑ x ∈ T, (⌊(m : ℝ) * c x⌋ : ℝ) * (L x i : ℝ)) + ∑ x ∈ T, |(L x i : ℝ)| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact floor_mul_error _ _
  rw [← Int.cast_le (R := ℝ)]
  simp only [labelWeight, Pi.add_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, Int.cast_id, Int.cast_neg, Int.cast_sum, Int.cast_abs, Int.cast_add, Int.cast_mul]
  linarith only [hb, he]

variable [Fintype ι]

/-- A nonempty real base region and positive cut level supply the interior
label needed to identify a standard open with the torus. -/
theorem strictLabel_exists (d n : ℕ) (hd : 0 < d) (T : Finset M) (c : M → ℝ)
    (h : ∀ i, 0 ≤ (lam i : ℝ) + ∑ x ∈ T, c x * (L x i : ℝ)) :
    ∃ p, StrictLabel L lam (d : ℤ) n p := by
  let E (i : ι) := ∑ x ∈ T, |L x i|
  let m : ℤ := n + (∑ i, E i) + 1
  let y := ∑ x ∈ T, ⌊(m : ℝ) * c x⌋ • x
  let p : Label M n := (m, y, fun _ => 1)
  have hE (i : ι) : 0 ≤ E i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hm : 0 < m := by
    have he : 0 ≤ ∑ i, E i := Finset.sum_nonneg fun i _ => hE i
    dsimp only [m]
    omega
  have hw (i : ι) : -E i ≤ labelWeight L lam m y i :=
    rounded_weight_bound L lam T c m hm.le i (h i)
  have hI (I : Finset ι) : 0 < labelHalfspace L lam d I p := by
    change 0 < m * (d : ℤ) + (∑ i ∈ I, labelWeight L lam m y i) - ∑ _ : Fin n, (1 : ℤ)
    have hs : (∑ i ∈ I, -E i) ≤ ∑ i ∈ I, labelWeight L lam m y i :=
      Finset.sum_le_sum fun i _ => hw i
    rw [Finset.sum_neg_distrib] at hs
    have ht : (∑ i ∈ I, E i) ≤ ∑ i, E i :=
      Finset.sum_le_sum_of_subset_of_nonneg I.subset_univ fun i _ _ => hE i
    have hmd : m ≤ m * (d : ℤ) := le_mul_of_one_le_right hm.le (by omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have he : m = n + (∑ i, E i) + 1 := rfl
    omega
  have hp : p ∈ labelCone L lam d n :=
    ⟨hm.le, fun _ => zero_le_one, fun I => (hI I).le⟩
  exact ⟨⟨p, hp⟩, hm, fun _ => zero_lt_one, hI⟩

end Cutting.Degeneration

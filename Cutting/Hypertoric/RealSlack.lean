module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Real slack on a sign region and on the extended core

Part I, §4.3, equation (25) and Lemmas 4.2–4.3. We work with the values of the
affine forms at a fixed point. In the moment-map calculation, `a i` and `b i`
are half the squared norms of the two coordinates in the ith pair.
-/

@[expose] public section

namespace Cutting.Hypertoric

variable {ι : Type*} [Fintype ι]

/-- The slack contributed by the negative values of the affine forms. -/
noncomputable def realSlack (ℓ : ι → ℝ) : ℝ := ∑ i, max 0 (-ℓ i)

/-- Lemma 4.2. A zero value may belong to either side of the sign region. -/
theorem realSlack_on_region (ℓ : ι → ℝ) (A : Finset ι)
    (hin : ∀ i ∈ A, ℓ i ≤ 0) (hout : ∀ i ∉ A, 0 ≤ ℓ i) :
    realSlack ℓ = -(∑ i ∈ A, ℓ i) := by
  rw [realSlack, ← Finset.sum_neg_distrib, ← Finset.sum_subset A.subset_univ]
  · exact Finset.sum_congr rfl fun i hi => max_eq_right (neg_nonneg.mpr (hin i hi))
  · exact fun i _ hi => max_eq_left (neg_nonpos.mpr (hout i hi))

private theorem slackTerm_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max 0 (-(a - b)) ≤ b := by
  rw [neg_sub]
  exact max_le hb (sub_le_self _ ha)

private theorem slackTerm_eq_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max 0 (-(a - b)) = b ↔ a = 0 ∨ b = 0 := by
  rw [neg_sub]
  constructor
  · intro h
    rcases max_choice 0 (b - a) with h₀ | h₁
    · exact Or.inr (h.symm.trans h₀)
    · exact Or.inl (sub_eq_self.mp (h₁.symm.trans h))
  · rintro (rfl | rfl)
    · rw [sub_zero, max_eq_right hb]
    · rw [zero_sub, max_eq_left (neg_nonpos.mpr ha)]

/-- Lemma 4.3. The cutting Hamiltonian bounds the slack from above. -/
theorem realSlack_le_sum {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    realSlack (fun i => a i - b i) ≤ ∑ i, b i := by
  unfold realSlack
  exact Finset.sum_le_sum fun i _ => slackTerm_le (ha i) (hb i)

/-- Lemma 4.3. Equality holds precisely when each pair has a zero coordinate. -/
theorem realSlack_eq_sum_iff {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    realSlack (fun i => a i - b i) = ∑ i, b i ↔ ∀ i, a i = 0 ∨ b i = 0 := by
  have hle : ∀ i ∈ Finset.univ, max 0 (-(a i - b i)) ≤ b i :=
    fun i _ => slackTerm_le (ha i) (hb i)
  rw [realSlack, Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · exact fun h i => (slackTerm_eq_iff (ha i) (hb i)).mp (h i (Finset.mem_univ i))
  · exact fun h i _ => (slackTerm_eq_iff (ha i) (hb i)).mpr (h i)

end Cutting.Hypertoric

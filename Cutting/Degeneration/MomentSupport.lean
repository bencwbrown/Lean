module

public import Cutting.Degeneration.IntegralSupport
public import Cutting.Degeneration.TaggedMoment

/-!
# A semi-invariant detecting the full support of a balanced point

The moment equations give a nonnegative real relation with tag mass one.
The integral witness produces a nonzero monomial of positive tag degree.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {I J : Type} [Fintype I] {W : J → Option I → ℤ} {x : Option I → ℂ}

omit [Fintype I] in
theorem mass_nonneg (x : Option I → ℂ) (i : Option I) : 0 ≤ mass x i := by
  cases i with
  | none => exact zero_le_one
  | some _ => exact div_nonneg (Complex.normSq_nonneg _) (le_of_lt zero_lt_two)

omit [Fintype I] in
theorem mass_pos_iff (hx : x none ≠ 0) (i : Option I) : 0 < mass x i ↔ x i ≠ 0 := by
  cases i with
  | none => exact iff_of_true zero_lt_one hx
  | some i => rw [mass,div_pos_iff_of_pos_right zero_lt_two,Complex.normSq_pos]

theorem balanced_support (hx : x none ≠ 0) (hw : Balanced W x) :
    ∃ n, Neutral W n ∧ ∀ i, 0 < n i ↔ x i ≠ 0 := by
  obtain ⟨n,hn,hs⟩ := integral_support W (mass x) (mass_nonneg x) hw
  exact ⟨n,hn,fun i => (hs i).trans (mass_pos_iff hx i)⟩

theorem support_monomial_ne_zero {n : Option I → ℕ}
    (hs : ∀ i, 0 < n i → x i ≠ 0) : (∏ i, x i ^ n i) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rcases Nat.eq_zero_or_pos (n i) with h | h
  · simp [h]
  exact pow_ne_zero _ (hs i h)

theorem balanced_nonvanishing (hx : x none ≠ 0) (hw : Balanced W x) :
    ∃ n, Neutral W n ∧ 0 < n none ∧ (∏ i, x i ^ n i) ≠ 0 := by
  obtain ⟨n,hn,hs⟩ := balanced_support hx hw
  exact ⟨n,hn,(hs none).mpr hx,support_monomial_ne_zero fun i => (hs i).mp⟩

end Cutting.Degeneration

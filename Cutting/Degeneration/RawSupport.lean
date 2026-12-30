module

public import Cutting.Degeneration.CutFrame
public import Cutting.Degeneration.CutNeutral

/-!
# Detecting a nonvanishing metric monomial from an algebraic section

Each algebraic slot has rotation weight one and zero pair difference.
A nonzero product, an auxiliary coordinate or a transverse metric
coordinate can supply this weight. If they all vanish, linearity of
the frame inverse forces all slots to vanish. In that case a nonzero
monomial uses none of them.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric AddMonoidAlgebra

variable {ι M : Type} [Fintype ι] [AddCommGroup M] {n : ℕ}
  {P : ι → ι → ℤ} {D : M →+ (ι → ℤ)} {lam : ι → ℤ}
  {E : Set (ι → ℝ)} {K : Subgroup (ι → Circle)}
  {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {A : ι → Fin n → ℂ}
  {c : ι → ℂ} {R : (ι → ℂ) →L[ℂ] Axis (Fin n)} {t : ℝ}

private theorem allocate_slots (R : (ι → ℂ) →L[ℂ] Axis (Fin n)) (t : ℝ)
    (x : ArrayPoint ι n) (k : Slots n →₀ ℕ)
    (hne : (∏ j, slotCoords R (physical t x) j ^ k j) ≠ 0) :
    ∃ (f : ι → ℕ) (g : Option (Fin n) → ℕ),
      (∑ i, f i) + (∑ j, g j) = k.degree ∧
      (∀ i, f i ≠ 0 → x (some (.inl (.inl i))) ≠ 0 ∧ x (some (.inl (.inr i))) ≠ 0) ∧
      (∀ j, g j ≠ 0 → x (some (.inr j)) ≠ 0) := by
  classical
  by_cases hp : ∃ i, x (some (.inl (.inl i))) ≠ 0 ∧ x (some (.inl (.inr i))) ≠ 0
  · obtain ⟨i, hi⟩ := hp
    refine ⟨fun a => if a = i then k.degree else 0, 0, by simp, ?_, by simp⟩
    intro a ha
    by_cases he : a = i
    · exact he.symm ▸ hi
    · simp [he] at ha
  by_cases hy : ∃ j, x (some (.inr j)) ≠ 0
  · obtain ⟨j, hj⟩ := hy
    refine ⟨0, fun a => if a = j then k.degree else 0, by simp, by simp, ?_⟩
    intro a ha
    by_cases he : a = j
    · exact he.symm ▸ hj
    · simp [he] at ha
  push Not at hp hy
  have hp0 : products (physical t x) = 0 := by
    funext i
    change x (some (.inl (.inl i))) * x (some (.inl (.inr i))) = 0
    by_cases he : x (some (.inl (.inl i))) = 0
    · rw [he, zero_mul]
    · rw [hp i he, mul_zero]
  have hs : slotCoords R (physical t x) = 0 := by
    funext j
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun i => ?_) a) j <;>
      simp only [slotCoords, hp0, map_zero, Fin.cons_zero, Fin.cons_succ] <;>
      simp [physical, hy]
  have hk : k = 0 := by
    ext j
    by_contra hj
    have := Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ _)
    simp [hs, zero_pow (show k j ≠ 0 from hj)] at this
  exact ⟨0, 0, by simp [hk], by simp, by simp⟩

theorem CutWeights.neutral_of_raw (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (d : ℕ) (x : pointsAt L t) (m : ℕ) (hm : 0 < m) (a : M)
    (e : (ι ⊕ ι) →₀ ℕ) (k : Slots n →₀ ℕ)
    (hβ : difference e = labelWeight D lam m a) (hD : rotationDegree e + k.degree = m*d)
    (hne : H.eval x (single m (raw (axis A (t : ℂ)) e k)) ≠ 0) :
    ∃ v, Neutral (rows n P lam d) v ∧ 0 < v none ∧ (∏ i, x.val i ^ v i) ≠ 0 := by
  rw [CutFrame.eval, pairPoint_raw, mul_ne_zero_iff, mul_ne_zero_iff] at hne
  obtain ⟨⟨he, hk⟩, hb⟩ := hne
  have he' (i : ι ⊕ ι) : x.val (some (.inl i)) ^ e i ≠ 0 := by
    have hi := Finset.prod_ne_zero_iff.mp he i (Finset.mem_univ _)
    rcases i with i | i
    · exact hi
    · rw [pairCoords, div_pow, div_ne_zero_iff] at hi
      exact hi.1
  obtain ⟨f, g, hfg, hf, hg⟩ := allocate_slots R t x.val k hk
  let v : Option (Position ι n) → ℕ
    | none => m
    | some (.inl (.inl i)) => e (.inl i) + f i
    | some (.inl (.inr i)) => e (.inr i) + f i
    | some (.inr j) => g j
  refine ⟨v, (hw.neutral d v).mpr ⟨a, ?_, ?_⟩, hm, Finset.prod_ne_zero_iff.mpr ?_⟩
  · change difference (pairPowers v) = labelWeight D lam m a
    rw [← hβ]
    funext i
    simp [difference, v]
  · change (∑ i, (e (.inr i) + f i)) + (∑ j, g j) = m*d
    rw [Finset.sum_add_distrib, add_assoc, hfg]
    exact hD
  · rintro (_|((i|i)|j)) _
    · exact hb
    · simp only [v, pow_add]
      refine mul_ne_zero (he' _) ?_
      by_cases h : f i = 0
      · simp [h]
      · exact pow_ne_zero _ (hf i h).1
    · simp only [v, pow_add]
      refine mul_ne_zero (he' _) ?_
      by_cases h : f i = 0
      · simp [h]
      · exact pow_ne_zero _ (hf i h).2
    · by_cases h : g j = 0
      · simp [v, h]
      · exact pow_ne_zero _ (hg j h)

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.RegularFamily
public import Cutting.Degeneration.PlaneForm
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Ring

/-!
# The flat Kähler structure in the transport coordinates

The ambient space carries the Euclidean pairing divided by 2π.
The parameter contributes one complex plane, while q and v only
record the graph equations and contribute no metric terms.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Sum the contributions of the parameter, z, w, U and y in that order. -/
def coordinateSum {E : Type*} [AddCommMonoid E]
    (f : (Ambient ι κ →L[ℝ] ℂ) → E) : E :=
  let r := ContinuousLinearMap.snd ℝ ℂ ((ι → ℂ) × (ι → ℂ) × (κ → ℂ) × ℂ)
  let s := (ContinuousLinearMap.snd ℝ _ _).comp r
  let t := (ContinuousLinearMap.snd ℝ _ _).comp s
  f (ContinuousLinearMap.fst ℝ _ _) +
    (∑ i : ι, f ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp r))) +
    (∑ i : ι, f ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp s))) +
    (∑ j : κ, f ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℝ _ _).comp t))) +
    f ((ContinuousLinearMap.snd ℝ _ _).comp t)

/-- The constant real two-form in period-one coordinates. -/
def flatForm (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Ambient ι κ [⋀^Fin 2]→L[ℝ] ℝ :=
  coordinateSum (ι := ι) (κ := κ) fun p => (standardForm 0).compContinuousLinearMap p

theorem flatForm_apply (u v : Ambient ι κ) :
    flatForm ι κ ![u, v] =
      (planeDet u.1 v.1 + (∑ i, planeDet (u.2.1 i) (v.2.1 i)) +
        (∑ i, planeDet (u.2.2.1 i) (v.2.2.1 i)) +
        (∑ j, planeDet (u.2.2.2.1 j) (v.2.2.2.1 j)) +
        planeDet u.2.2.2.2 v.2.2.2.2) / (2 * Real.pi) := by
  simp only [flatForm, coordinateSum, add_apply, sum_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, standardForm_apply,
    div_eq_inv_mul, mul_add, Finset.mul_sum]
  rfl

/-- The real metric corresponding to the period-one form. -/
def flatMetric (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Ambient ι κ →L[ℝ] Ambient ι κ →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • coordinateSum (ι := ι) (κ := κ) fun p =>
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (Complex.reCLM.comp p) (Complex.reCLM.comp p) +
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (Complex.imCLM.comp p) (Complex.imCLM.comp p)

theorem flatMetric_apply (u v : Ambient ι κ) :
    flatMetric ι κ u v =
      (planeDot u.1 v.1 + (∑ i, planeDot (u.2.1 i) (v.2.1 i)) +
        (∑ i, planeDot (u.2.2.1 i) (v.2.2.1 i)) +
        (∑ j, planeDot (u.2.2.2.1 j) (v.2.2.2.1 j)) +
        planeDot u.2.2.2.2 v.2.2.2.2) / (2 * Real.pi) := by
  simp only [flatMetric, coordinateSum, add_apply, sum_apply, smul_apply,
    div_eq_inv_mul]
  rfl

theorem flatMetric_symm (u v : Ambient ι κ) :
    flatMetric ι κ u v = flatMetric ι κ v u := by
  have hs (a b : ℂ) : planeDot a b = planeDot b a := by unfold planeDot; ring
  simp only [flatMetric_apply, hs]

theorem flatMetric_I (u v : Ambient ι κ) :
    flatMetric ι κ (Complex.I • u) (Complex.I • v) = flatMetric ι κ u v := by
  have hs (a b : ℂ) : planeDot (Complex.I • a) (Complex.I • b) = planeDot a b := by
    simp [planeDot, add_comm]
  simp only [flatMetric_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hs]

theorem flatForm_eq_metric (u v : Ambient ι κ) :
    flatForm ι κ ![u, v] = flatMetric ι κ (Complex.I • u) v := by
  have hs (a b : ℂ) : planeDot (Complex.I • a) b = planeDet a b := by
    simp [planeDot, planeDet, sub_eq_add_neg, add_comm]
  simp only [flatForm_apply, flatMetric_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hs]

private theorem sq_nonneg_sum {α : Type*} [Fintype α] (f : α → ℂ) :
    0 ≤ ∑ i, Complex.normSq (f i) :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem flatMetric_self (u : Ambient ι κ) :
    flatMetric ι κ u u = ambientLength u ^ 2 / (2 * Real.pi) := by
  have hs (a : ℂ) : planeDot a a = Complex.normSq a := by rw [planeDot, Complex.normSq_apply]
  rw [ambientLength, Real.sq_sqrt (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg_sum _)) (sq_nonneg_sum _))
    (sq_nonneg_sum _)) (Complex.normSq_nonneg _))]
  simp only [flatMetric_apply, hs]

private theorem zero_of_sq_sum {α : Type*} [Fintype α] {f : α → ℂ}
    (hf : (∑ i, Complex.normSq (f i)) = 0) : f = 0 := by
  funext i
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (f j))).mp hf i (Finset.mem_univ _))

theorem flatMetric_pos {u : Ambient ι κ} (hu : u ≠ 0) : 0 < flatMetric ι κ u u := by
  rw [flatMetric_self, ambientLength]
  have h₁ := Complex.normSq_nonneg u.1
  have h₂ := sq_nonneg_sum u.2.1
  have h₃ := sq_nonneg_sum u.2.2.1
  have h₄ := sq_nonneg_sum u.2.2.2.1
  have h₅ := Complex.normSq_nonneg u.2.2.2.2
  have ha := add_nonneg h₁ h₂
  have hb := add_nonneg ha h₃
  have hc := add_nonneg hb h₄
  rw [Real.sq_sqrt (add_nonneg hc h₅)]
  refine div_pos (lt_of_le_of_ne (add_nonneg hc h₅) (fun h => hu ?_))
    (mul_pos zero_lt_two Real.pi_pos)
  obtain ⟨hC, hy⟩ := (add_eq_zero_iff_of_nonneg hc h₅).mp h.symm
  obtain ⟨hB, hU⟩ := (add_eq_zero_iff_of_nonneg hb h₄).mp hC
  obtain ⟨hA, hw⟩ := (add_eq_zero_iff_of_nonneg ha h₃).mp hB
  obtain ⟨ht, hz⟩ := (add_eq_zero_iff_of_nonneg h₁ h₂).mp hA
  exact Prod.ext (Complex.normSq_eq_zero.mp ht) (Prod.ext (zero_of_sq_sum hz)
    (Prod.ext (zero_of_sq_sum hw) (Prod.ext (zero_of_sq_sum hU) (Complex.normSq_eq_zero.mp hy))))

end Cutting.Degeneration.Transport

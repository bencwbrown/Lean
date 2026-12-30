module

public import Cutting.Degeneration.TransportFlat
import Mathlib.Tactic.Ring

/-!
# The unitary diagonal rotations on the transport chart

The phases r act separately on the z entries. The products zᵢwᵢ and U
all rotate by the same phase c, while y may rotate by an independent
phase e. Taking e = c gives the cutting circle when r is trivial.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Multiply each entry by its own scalar. -/
def diagonalPhase (r : ι → ℂ) : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => r i • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ)

/-- Diagonal action in the ambient coordinates (τ,z,w,U,y). -/
def rotateAmbient (κ : Type*) [Fintype κ] (r : ι → ℂ) (c e : ℂ) :
    Ambient ι κ →L[ℝ] Ambient ι κ :=
  (ContinuousLinearMap.id ℝ ℂ).prodMap ((diagonalPhase r).prodMap
    ((diagonalPhase fun i => c / r i).prodMap
      ((c • ContinuousLinearMap.id ℝ (κ → ℂ)).prodMap (e • ContinuousLinearMap.id ℝ ℂ))))

def chosenPhase (ℓ : ι → ℝ) (r : ι → ℂ) (c : ℂ) (i : ι) : ℂ :=
  if 0 < ℓ i then r i else c / r i

/-- Both q and s carry weight one for c. -/
def rotateModel (κ : Type*) [Fintype κ] (ℓ : ι → ℝ) (r : ι → ℂ) (c e : ℂ) :
    Model ι κ →L[ℝ] Model ι κ :=
  (ContinuousLinearMap.id ℝ ℂ).prodMap ((diagonalPhase (chosenPhase ℓ r c)).prodMap
    ((c • ContinuousLinearMap.id ℝ (Axis κ)).prodMap (e • ContinuousLinearMap.id ℝ ℂ)))

variable {r : ι → ℂ} {c e : ℂ}

private theorem phase_ne_zero {a : ℂ} (h : Complex.normSq a = 1) : a ≠ 0 :=
  fun h0 => one_ne_zero (h.symm.trans (Complex.normSq_eq_zero.mpr h0))

omit [Fintype ι] in
theorem chosenPhase_unit (ℓ : ι → ℝ) (hr : ∀ i, Complex.normSq (r i) = 1)
    (hc : Complex.normSq c = 1) (i : ι) : Complex.normSq (chosenPhase ℓ r c i) = 1 := by
  unfold chosenPhase
  split
  · exact hr i
  · rw [Complex.normSq_div, hc, hr, div_one]

omit [Fintype ι] in
theorem rotateModel_mem (ℓ : ι → ℝ) (hr : ∀ i, Complex.normSq (r i) = 1)
    (hc : Complex.normSq c = 1) (e : ℂ) {b : Model ι κ} (hb : b ∈ domain ι κ) :
    rotateModel κ ℓ r c e b ∈ domain ι κ := by
  intro i
  exact mul_ne_zero (phase_ne_zero (chosenPhase_unit ℓ hr hc i)) (hb i)

omit [Fintype ι] in
theorem rotateModel_surjective (κ : Type*) [Fintype κ] (ℓ : ι → ℝ)
    (hr : ∀ i, Complex.normSq (r i) = 1) (hc : Complex.normSq c = 1)
    (he : Complex.normSq e = 1) : Function.Surjective (rotateModel κ ℓ r c e) := by
  intro b
  refine ⟨(b.1, fun i => b.2.1 i / chosenPhase ℓ r c i, c⁻¹ • b.2.2.1, b.2.2.2 / e),
    Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_))⟩
  · exact mul_div_cancel₀ _ (phase_ne_zero (chosenPhase_unit ℓ hr hc i))
  · exact smul_inv_smul₀ (phase_ne_zero hc) _
  · exact mul_div_cancel₀ _ (phase_ne_zero he)

omit [Fintype ι] in
/-- The linear action commutes with the chart. No nonzero-product
condition is needed. -/
theorem writeChart_rotate (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (_hr : ∀ i, Complex.normSq (r i) = 1) (hc : Complex.normSq c = 1) (e : ℂ)
    (b : Model ι κ) :
    writeChart L ℓ (rotateModel κ ℓ r c e b) = rotateAmbient κ r c e (writeChart L ℓ b) := by
  have ha : axisPoint (rotateModel κ ℓ r c e b) = c • axisPoint b :=
    Prod.ext rfl (smul_comm b.1 c b.2.2.1.2)
  have hp (i : ι) : L (axisPoint (rotateModel κ ℓ r c e b)) i = c * L (axisPoint b) i := by
    rw [ha, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
    (Prod.ext (smul_comm (1 - b.1) c b.2.2.1.2) rfl)))
  · change (if 0 < ℓ i then chosenPhase ℓ r c i * b.2.1 i else
        L (axisPoint (rotateModel κ ℓ r c e b)) i / (chosenPhase ℓ r c i * b.2.1 i)) =
      r i * (if 0 < ℓ i then b.2.1 i else L (axisPoint b) i / b.2.1 i)
    by_cases hi : 0 < ℓ i
    · simp [chosenPhase, hi]
    · rw [hp, chosenPhase, ite_eq_right hi, ite_eq_right hi, ite_eq_right hi,
        ← div_mul_div_comm, div_div_eq_mul_div, mul_div_cancel_left₀ _ (phase_ne_zero hc)]
  · change (if 0 < ℓ i then
        L (axisPoint (rotateModel κ ℓ r c e b)) i / (chosenPhase ℓ r c i * b.2.1 i)
        else chosenPhase ℓ r c i * b.2.1 i) =
      c / r i * (if 0 < ℓ i then L (axisPoint b) i / b.2.1 i else b.2.1 i)
    by_cases hi : 0 < ℓ i
    · simp only [hp, chosenPhase, ite_eq_left hi, div_mul_div_comm]
    · simp [chosenPhase, hi]

private theorem planeDot_phase {a : ℂ} (ha : Complex.normSq a = 1) (u v : ℂ) :
    planeDot (a * u) (a * v) = planeDot u v := by
  calc
    _ = Complex.normSq a * planeDot u v := by
      simp only [planeDot, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
      ring
    _ = _ := by rw [ha, one_mul]

theorem flatMetric_rotate (hr : ∀ i, Complex.normSq (r i) = 1)
    (hc : Complex.normSq c = 1) (he : Complex.normSq e = 1) (u v : Ambient ι κ) :
    flatMetric ι κ (rotateAmbient κ r c e u) (rotateAmbient κ r c e v) =
      flatMetric ι κ u v := by
  have hw (i : ι) : Complex.normSq (c / r i) = 1 := by
    rw [Complex.normSq_div, hc, hr, div_one]
  rw [flatMetric_apply, flatMetric_apply]
  change (planeDot u.1 v.1 +
      (∑ i, planeDot (r i * u.2.1 i) (r i * v.2.1 i)) +
      (∑ i, planeDot (c / r i * u.2.2.1 i) (c / r i * v.2.2.1 i)) +
      (∑ j, planeDot (c * u.2.2.2.1 j) (c * v.2.2.2.1 j)) +
      planeDot (e * u.2.2.2.2) (e * v.2.2.2.2)) / (2 * Real.pi) = _
  simp only [planeDot_phase (hr _), planeDot_phase (hw _), planeDot_phase hc, planeDot_phase he]

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.FamilyGradient
public import Cutting.Degeneration.PositiveVelocity
public import Cutting.Degeneration.HorizontalMoments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-!
# Conservation of the moments without a regular balance

At positive parameter the real infinitesimal weights are velocities
even at simultaneous zeros of a pair. Their pairing with the gradient
vanishes because they keep the parameter fixed. Rotation by i then
gives the three moment identities without using a sign chart.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {p : Ambient ι κ}

theorem positive_weightVelocity (hf : p ∈ family L) (ht : p.1 ≠ 0)
    (r : ι → ℂ) (c d : ℂ) : FamilyVelocity L p (weightVelocity p r c d) := by
  obtain ⟨b,hb,hu⟩ := hf
  apply stratumVelocity_realised hb hu ht
  refine ⟨?_, c • b, ?_, ?_⟩
  · intro i hz hw
    simp [weightVelocity, hz, hw]
  · intro i
    rw [map_smul, ← hb]
    simp only [weightVelocity, Pi.smul_apply, smul_eq_mul, products]
    ring
  · intro j
    have h : (1 - p.1) * b.2 j = p.1 * p.2.2.2.1 j := congrFun hu j
    simp only [weightVelocity, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, neg_zero,
      zero_mul, zero_add]
    rw [mul_left_comm, h, mul_left_comm]

omit [Fintype ι] [Fintype κ] in
private theorem weightVelocity_I (r : ι → ℂ) (c d : ℂ) :
    weightVelocity p (fun i => Complex.I * r i) (Complex.I * c) (Complex.I * d) =
      Complex.I • weightVelocity p r c d := by
  refine Prod.ext (smul_zero _).symm (Prod.ext (funext fun i => ?_)
    (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) ?_)))
  all_goals simp only [weightVelocity, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    ← mul_sub, mul_assoc]

/-- Positive-time field velocities annihilate all retained moments. -/
theorem positive_field_moments (hf : p ∈ family L)
    (hg : IsFamilyGradient L p (familyGradient L p)) (ht : p.1 ≠ 0) :
    let X := -(familyField L p)
    fderiv ℝ balance p X = 0 ∧ fderiv ℝ amount p X = 0 ∧
      fderiv ℝ coordMoment p.2.2.2.2 X.2.2.2.2 = 0 := by
  intro X
  have H (r : ι → ℝ) (c d : ℝ) :
      (∑ i, r i * fderiv ℝ balance p X i) + c * fderiv ℝ amount p X +
        d * fderiv ℝ coordMoment p.2.2.2.2 X.2.2.2.2 = 0 := by
    let Y := weightVelocity p (fun i => (r i : ℂ)) (c : ℂ) ((c + d : ℝ) : ℂ)
    have hY : flatMetric ι κ (familyGradient L p) Y = 0 := hg.2 Y
      (positive_weightVelocity hf ht _ _ _)
    have hXY : flatMetric ι κ X Y = 0 := by
      simp only [X, familyField, ← neg_smul, map_smul, smul_apply, hY, smul_zero]
    have h := flatForm_rotation p X r c d
    rw [weightVelocity_I, flatForm_eq_metric, flatMetric_I, hXY] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right (mul_pos zero_lt_two Real.pi_pos).ne'
  refine ⟨?_, ?_, ?_⟩
  · classical
    funext i
    simpa using H (fun j => if j = i then 1 else 0) 0 0
  · simpa using H 0 1 0
  · simpa using H 0 0 1

private theorem stationary_positive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : f t = f 1 := by
  have he := (convex_Ioc (𝕜 := ℝ) (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun _ => 0) (C := 0) (fun s hs => (h s hs).hasDerivWithinAt)
    (by simp) ⟨zero_lt_one,le_rfl⟩ ht
  simpa [sub_eq_zero] using he

/-- A positive-time trajectory keeps the initial balance, cutting moment
and auxiliary moment, including at singular residual values. -/
theorem positive_moments {f : ℝ → Ambient ι κ}
    (hf : ∀ t ∈ Set.Ioc (0 : ℝ) 1, f t ∈ family L)
    (hg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, IsFamilyGradient L (f t) (familyGradient L (f t)))
    (hd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt f (-(familyField L (f t))) t)
    (hp : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (f t).1 = (t : ℂ))
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    balance (f t) = balance (f 1) ∧ amount (f t) = amount (f 1) ∧
    coordMoment (f t).2.2.2.2 = coordMoment (f 1).2.2.2.2 := by
  have hZ (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) 1) := positive_field_moments
    (hf s hs) (hg s hs) ((hp s hs).trans_ne (Complex.ofReal_ne_zero.mpr hs.1.ne'))
  have hc := coordMoment_contDiff.differentiable (by simp)
  have hb : Differentiable ℝ (balance (ι := ι) (κ := κ)) := by
    unfold balance
    fun_prop
  refine ⟨stationary_positive (f := balance ∘ f) ?_ ht,
    stationary_positive (f := amount ∘ f) ?_ ht,
    stationary_positive (f := fun s => coordMoment (f s).2.2.2.2) ?_ ht⟩
  · intro s hs
    rw [← (hZ s hs).1]
    exact (hb (f s)).hasFDerivAt.comp_hasDerivAt s (hd s hs)
  · intro s hs
    rw [← (hZ s hs).2.1]
    exact ((amount_smooth.differentiable (by simp)) (f s)).hasFDerivAt.comp_hasDerivAt s (hd s hs)
  · intro s hs
    have hy : HasDerivAt (fun u => (f u).2.2.2.2) (-(familyField L (f s))).2.2.2.2 s :=
      (hasFDerivAt_id (𝕜 := ℝ) (f s)).snd.snd.snd.snd.comp_hasDerivAt s (hd s hs)
    rw [← (hZ s hs).2.2]
    exact (hc _).hasFDerivAt.comp_hasDerivAt s hy

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.HorizontalMoments
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Conservation laws along a horizontal curve

We use derivatives within the time interval so the same argument
applies at its endpoints. The statements concern a given trajectory
and require no assumption that integral curves exist globally.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem stationary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → E} (h : ∀ t ∈ s, HasDerivWithinAt f 0 s t)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) : f t₀ = f t₁ := by
  have he := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0) (C := 0)
    h (by simp) h₁ h₀
  simpa [sub_eq_zero] using he

/-- The parameter of a curve moving with real speed −1 in the parameter
plane is known exactly, including at a closed endpoint of the interval. -/
theorem curve_parameter {s : Set ℝ} (hs : Convex ℝ s) {p v : ℝ → Model ι κ}
    (hd : ∀ t ∈ s, HasDerivWithinAt p (v t) s t) (hv : ∀ t ∈ s, (v t).1 = -1)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    (p t₁).1 = (p t₀).1 - ((t₁ - t₀ : ℝ) : ℂ) := by
  have h (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt (fun u => (p u).1 + (u : ℂ)) 0 s t := by
    have hτ : HasDerivWithinAt (fun u => (p u).1) (v t).1 s t :=
      (hasFDerivAt_id (𝕜 := ℝ) (p t)).fst.comp_hasDerivWithinAt t (hd t ht)
    have hr : HasDerivWithinAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) s t :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt.hasDerivWithinAt
    rw [hv t ht] at hτ
    rw [← neg_add_cancel (1 : ℂ)]
    exact hτ.add hr
  have he := stationary hs h h₁ h₀
  rw [Complex.ofReal_sub]
  apply eq_sub_iff_add_eq.mpr
  rw [← add_sub_assoc, he, add_sub_cancel_right]

/-- Symplectic horizontality alone forces the moments to be constant
over any interval of definition in the sign chart. -/
theorem horizontal_curve_moments (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    {s : Set ℝ} (hs : Convex ℝ s) {p v : ℝ → Model ι κ}
    (hp : Set.MapsTo p s (domain ι κ)) (hd : ∀ t ∈ s, HasDerivWithinAt p (v t) s t)
    (hh : ∀ t ∈ s, ∀ w : Model ι κ, w.1 = 0 →
      flatForm ι κ ![fderiv ℝ (writeChart L ℓ) (p t) (v t),
        fderiv ℝ (writeChart L ℓ) (p t) w] = 0)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    let a := writeChart L ℓ ∘ p
    balance (a t₀) = balance (a t₁) ∧ amount (a t₀) = amount (a t₁) ∧
    coordMoment (a t₀).2.2.2.2 = coordMoment (a t₁).2.2.2.2 := by
  let a := writeChart L ℓ ∘ p
  let X := fun t => fderiv ℝ (writeChart L ℓ) (p t) (v t)
  have hX (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt a (X t) s t :=
    (((writeChart_smooth L ℓ (hp ht)).restrict_scalars ℝ).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  have hZ (t : ℝ) (ht : t ∈ s) := horizontal_moments L ℓ (hp ht) (X t) (hh t ht)
  have hc := coordMoment_contDiff
  have hb : Differentiable ℝ (balance (ι := ι) (κ := κ)) := by
    apply differentiable_pi.mpr
    intro i
    have hd' := hc.differentiable (by simp)
    exact (hd'.comp (by fun_prop : Differentiable ℝ (fun a : Ambient ι κ => a.2.1 i))).sub
      (hd'.comp (by fun_prop : Differentiable ℝ (fun a : Ambient ι κ => a.2.2.1 i)))
  refine ⟨stationary (f := balance ∘ a) hs ?_ h₀ h₁, stationary (f := amount ∘ a) hs ?_ h₀ h₁,
    stationary (f := fun t => coordMoment (a t).2.2.2.2) hs ?_ h₀ h₁⟩
  · intro t ht
    rw [← (hZ t ht).1]
    exact (hb (a t)).hasFDerivAt.comp_hasDerivWithinAt t (hX t ht)
  · intro t ht
    rw [← (hZ t ht).2.1]
    exact ((amount_smooth.differentiable (by simp)) (a t)).hasFDerivAt.comp_hasDerivWithinAt t
      (hX t ht)
  · intro t ht
    have hy : HasDerivWithinAt (fun u => (a u).2.2.2.2) (X t).2.2.2.2 s t :=
      (hasFDerivAt_id (𝕜 := ℝ) (a t)).snd.snd.snd.snd.comp_hasDerivWithinAt t (hX t ht)
    rw [← (hZ t ht).2.2]
    exact ((hc.differentiable (by simp)) (a t).2.2.2.2).hasFDerivAt.comp_hasDerivWithinAt t hy

end Cutting.Degeneration.Transport

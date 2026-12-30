module

public import Cutting.Degeneration.HorizontalVariation
public import Cutting.Degeneration.GradientHamiltonian
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Symplectic pairing of transported vertical vectors

Differentiate the identity dτ(V) = −1 to see that the variational
equation preserves verticality. For two vertical variations the only
other input is the contraction identity on each open sign chart.
The argument works unchanged when τ or q vanishes.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ}
  {p u v : ℝ → Model ι κ} {t : ℝ}

/-- The first component of the field is constant on the open domain. -/
theorem variation_parameter (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : p t ∈ domain ι κ)
    (hu : HasDerivAt u (fderiv ℝ (gradientHamiltonian L ℓ) (p t) (u t)) t) :
    HasDerivAt (fun s => (u s).1) 0 t := by
  have he : (fun x => (gradientHamiltonian L ℓ x).1) =ᶠ[𝓝 (p t)] fun _ => -1 :=
    eventually_of_mem ((domain_open ι κ).mem_nhds hb) fun _ h => gradientHamiltonian_parameter hL ℓ h
  have hd := ((gradientHamiltonian_smooth hL ℓ hb).differentiableAt
    (by simp)).hasFDerivAt.fst
  have hz : (fderiv ℝ (gradientHamiltonian L ℓ) (p t) (u t)).1 = 0 :=
    DFunLike.congr_fun
      (hd.unique ((hasFDerivAt_const (-1 : ℂ) (p t)).congr_of_eventuallyEq he)) (u t)
  rw [← hz]
  exact (hasFDerivAt_id (𝕜 := ℝ) (u t)).fst.comp_hasDerivAt t hu

/-- Variation of the pulled back pairing is zero when the two tangent
vectors lie in the kernel of the parameter differential. -/
theorem variation_pairing (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : p t ∈ domain ι κ) (hp : HasDerivAt p (gradientHamiltonian L ℓ (p t)) t)
    (hu : HasDerivAt u (fderiv ℝ (gradientHamiltonian L ℓ) (p t) (u t)) t)
    (hv : HasDerivAt v (fderiv ℝ (gradientHamiltonian L ℓ) (p t) (v t)) t)
    (hu₀ : (u t).1 = 0) (hv₀ : (v t).1 = 0) :
    HasDerivAt (fun s => inducedForm L ℓ (p s) ![u s,v s]) 0 t := by
  let B : Ambient ι κ →L[ℝ] Ambient ι κ →L[ℝ] ℝ :=
    (flatMetric ι κ).comp (Complex.I • ContinuousLinearMap.id ℝ (Ambient ι κ))
  have he (X Y : Ambient ι κ) : B X Y = flatForm ι κ ![X,Y] := (flatForm_eq_metric X Y).symm
  have hB (X Y : Ambient ι κ) : B X Y = -B Y X := by rw [he, he, form_skew]
  have hhor (w : Model ι κ) (hw : w.1 = 0) :
      ∀ᶠ x in 𝓝 (p t), B (pushedField (writeChart L ℓ) (gradientHamiltonian L ℓ) x)
        (chartTangent L ℓ x w) = 0 := by
    filter_upwards [(domain_open ι κ).mem_nhds hb] with x hx
    change B (chartTangent L ℓ x (gradientHamiltonian L ℓ x)) (chartTangent L ℓ x w) = 0
    rw [he, ← inducedForm_apply, gradientHamiltonian_form hL ℓ hx, hw, Complex.zero_im, mul_zero]
  have h := horizontal_variation B hB ((writeChart_smooth L ℓ hb).restrict_scalars ℝ)
    ((gradientHamiltonian_smooth hL ℓ hb).differentiableAt (by simp))
    hp hu hv (hhor _ hu₀) (hhor _ hv₀)
  simpa only [he, inducedForm_apply, chartTangent] using h

private theorem stationary_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → E} (h : ∀ r ∈ s, HasDerivAt f 0 r)
    (h₀ : 0 ∈ s) (ht : t ∈ s) : f t = f 0 := by
  have he := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0) (C := 0)
    (fun r hr => (h r hr).hasDerivWithinAt) (by simp) h₀ ht
  simpa [sub_eq_zero] using he

/-- Vertical initial data give vertical variations with unchanged
pairing throughout any interval on which the three equations hold. -/
theorem variation_invariant (hL : Function.Injective L) (ℓ : ι → ℝ)
    {s : Set ℝ} (hs : Convex ℝ s) (hb : Set.MapsTo p s (domain ι κ))
    (hp : ∀ t ∈ s, HasDerivAt p (gradientHamiltonian L ℓ (p t)) t)
    (hu : ∀ t ∈ s, HasDerivAt u (fderiv ℝ (gradientHamiltonian L ℓ) (p t) (u t)) t)
    (hv : ∀ t ∈ s, HasDerivAt v (fderiv ℝ (gradientHamiltonian L ℓ) (p t) (v t)) t)
    (h₀ : 0 ∈ s) (ht : t ∈ s) (hu₀ : (u 0).1 = 0) (hv₀ : (v 0).1 = 0) :
    (u t).1 = 0 ∧ (v t).1 = 0 ∧
    inducedForm L ℓ (p t) ![u t,v t] = inducedForm L ℓ (p 0) ![u 0,v 0] := by
  have hU (r : ℝ) (hr : r ∈ s) : (u r).1 = 0 :=
    (stationary_variation hs (fun j hj => variation_parameter hL ℓ (hb hj) (hu j hj)) h₀ hr).trans hu₀
  have hV (r : ℝ) (hr : r ∈ s) : (v r).1 = 0 :=
    (stationary_variation hs (fun j hj => variation_parameter hL ℓ (hb hj) (hv j hj)) h₀ hr).trans hv₀
  exact ⟨hU t ht, hV t ht, stationary_variation hs
    (fun j hj => variation_pairing hL ℓ (hb hj) (hp j hj) (hu j hj) (hv j hj)
      (hU j hj) (hV j hj)) h₀ ht⟩

end Cutting.Degeneration.Transport

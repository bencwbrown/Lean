module

public import Cutting.Degeneration.LocalGradientCurve
public import Cutting.Degeneration.GradientRotation
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Transport between two prescribed times

The relation records a single integral curve on an open interval
containing both times. Translation interchanges the endpoints without
changing the autonomous equation. Uniqueness makes transport single
valued in both directions wherever such curves exist.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {t : ℝ}
  {a a' a'' : Ambient ι κ}

/-- Time t along the gradient–Hamiltonian field, expressed at both
ends in the metric coordinates. -/
def FieldTransport (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (t : ℝ)
    (a a' : Ambient ι κ) : Prop :=
  ∃ (D : Set ℝ) (p : ℝ → Model ι κ), IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ t ∈ D ∧
    Set.MapsTo p D (domain ι κ) ∧
    (∀ u ∈ D, HasDerivAt p (gradientHamiltonian L ℓ (p u)) u) ∧
    writeChart L ℓ (p 0) = a ∧ writeChart L ℓ (p t) = a'

theorem FieldTransport.reverse (h : FieldTransport L ℓ t a a') :
    FieldTransport L ℓ (-t) a' a := by
  obtain ⟨D, p, ho, hc, h₀, ht, hm, hd, ha, ha'⟩ := h
  refine ⟨(fun u => u + t) ⁻¹' D, fun u => p (u + t),
    ho.preimage (continuous_id.add continuous_const), hc.translate_preimage_left t,
    ?_, ?_, fun _ hu => hm hu, fun u hu => (hd (u + t) hu).comp_add_const u t, ?_, ?_⟩
  · simpa only [Set.mem_preimage, zero_add] using ht
  · simpa only [Set.mem_preimage, neg_add_cancel] using h₀
  · simpa only [zero_add] using ha'
  · simpa only [neg_add_cancel] using ha

/-- The ambient starting point determines its chart coordinates.
Both solutions therefore agree on the intersection of their intervals. -/
theorem FieldTransport.unique (h : FieldTransport L ℓ t a a') (hL : Function.Injective L)
    (h' : FieldTransport L ℓ t a a'') : a' = a'' := by
  obtain ⟨D, p, ho, hc, h₀, ht, hm, hd, ha, ha'⟩ := h
  obtain ⟨E, q, ho', hc', h₀', ht', hm', hd', he, ha''⟩ := h'
  obtain ⟨R, hR⟩ := decoder_exists hL
  have hinit : p 0 = q 0 := by
    rw [← read_write hR ℓ (hm h₀), ← read_write hR ℓ (hm' h₀'), ha, he]
  have hsol := gradientCurve_unique hL ℓ (ho.inter ho') (hc.inter hc').isPreconnected
    (p := p) (q := q) (fun _ hu => hm hu.1)
    (fun u hu => hd u hu.1) (fun u hu => hd' u hu.2) (t₀ := 0) ⟨h₀, h₀'⟩ hinit
  rw [← ha', ← ha'', hsol (show t ∈ D ∩ E from ⟨ht, ht'⟩)]

/-- Distinct initial points cannot coalesce at the endpoint. -/
theorem FieldTransport.injective (h : FieldTransport L ℓ t a a') (hL : Function.Injective L)
    (h' : FieldTransport L ℓ t a'' a') : a = a'' :=
  h.reverse.unique hL h'.reverse

/-- Rotating both endpoints preserves the relation, with the same time. -/
theorem FieldTransport.rotate (h : FieldTransport L ℓ t a a') (hL : Function.Injective L)
    {r : ι → ℂ} {c e : ℂ} (hr : ∀ i, Complex.normSq (r i) = 1)
    (hc : Complex.normSq c = 1) (he : Complex.normSq e = 1) :
    FieldTransport L ℓ t (rotateAmbient κ r c e a) (rotateAmbient κ r c e a') := by
  obtain ⟨D, p, ho, hconv, h₀, ht, hm, hd, ha, ha'⟩ := h
  refine ⟨D, rotateModel κ ℓ r c e ∘ p, ho, hconv, h₀, ht,
    fun _ hu => rotateModel_mem ℓ hr hc e (hm hu), ?_, ?_, ?_⟩
  · intro u hu
    rw [Function.comp_apply, gradientHamiltonian_rotate hL ℓ hr hc he (hm hu)]
    exact (rotateModel κ ℓ r c e).hasFDerivAt.comp_hasDerivAt u (hd u hu)
  · rw [Function.comp_apply, writeChart_rotate L ℓ hr hc e, ha]
  · rw [Function.comp_apply, writeChart_rotate L ℓ hr hc e, ha']

end Cutting.Degeneration.Transport

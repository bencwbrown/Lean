module

public import Cutting.Degeneration.FieldTransport
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.PathConnected

/-!
# Composition of transport along the gradient–Hamiltonian field

After translating the second solution in time, the two open intervals overlap
at the intermediate point. Uniqueness makes the solutions agree on the whole
overlap, so gluing works for either sign of each time.
-/

@[expose] public noncomputable section

open Filter Topology Set

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ}

/-- Any two times on one solution determine a transport by their signed difference. -/
theorem fieldTransport_between {D : Set ℝ} {p : ℝ → Model ι κ} (ho : IsOpen D) (hs : Convex ℝ D)
    (hm : Set.MapsTo p D (domain ι κ)) (hd : ∀ t ∈ D, HasDerivAt p (gradientHamiltonian L ℓ (p t)) t)
    {r s : ℝ} (hr : r ∈ D) (hs' : s ∈ D) :
    FieldTransport L ℓ (s - r) (writeChart L ℓ (p r)) (writeChart L ℓ (p s)) := by
  refine ⟨(fun u => u + r) ⁻¹' D, fun u => p (u + r),
    ho.preimage (continuous_id.add continuous_const), hs.translate_preimage_left r,
    ?_, ?_, fun _ hu => hm hu, fun u hu => (hd (u + r) hu).comp_add_const u r, ?_, ?_⟩
  · simpa only [Set.mem_preimage, zero_add] using hr
  · simpa only [Set.mem_preimage, sub_add_cancel] using hs'
  · simp only [zero_add]
  · simp only [sub_add_cancel]

private theorem field_agree {D : Set ℝ} {p q : ℝ → Model ι κ}
    (ho : IsOpen D) (he : EqOn q p D)
    (hp : ∀ t ∈ D, HasDerivAt p (gradientHamiltonian L ℓ (p t)) t)
    {t : ℝ} (ht : t ∈ D) : HasDerivAt q (gradientHamiltonian L ℓ (q t)) t := by
  rw [he ht]
  exact (hp t ht).congr_of_eventuallyEq (eventually_of_mem (ho.mem_nhds ht) fun _ h => he h)

/-- Successive transports compose by addition of their signed times. -/
theorem FieldTransport.trans {t r : ℝ} {x y z : Ambient ι κ}
    (hxy : FieldTransport L ℓ t x y) (hL : Function.Injective L)
    (hyz : FieldTransport L ℓ r y z) : FieldTransport L ℓ (t + r) x z := by
  classical
  obtain ⟨D, p, hD, hc, h₀, ht, hm, hd, hx, hy⟩ := hxy
  obtain ⟨E, q, hE, hc', h₀', hr, hm', hd', hy', hz⟩ := hyz
  obtain ⟨R, hR⟩ := decoder_exists hL
  have he : p t = q 0 := by
    rw [← read_write hR ℓ (hm ht), ← read_write hR ℓ (hm' h₀'), hy, hy']
  let J := (fun s => s - t) ⁻¹' E
  let w := fun s => q (s - t)
  have hJ : IsOpen J := hE.preimage (continuous_id.sub continuous_const)
  have hJc : Convex ℝ J := by
    simpa only [J, sub_eq_add_neg] using hc'.translate_preimage_left (-t)
  have hJt : t ∈ J := by simpa only [J, mem_preimage, sub_self] using h₀'
  have hJe : t + r ∈ J := by simpa only [J, mem_preimage, add_sub_cancel_left] using hr
  have hw : ∀ s ∈ J, HasDerivAt w (gradientHamiltonian L ℓ (w s)) s :=
    fun s hs => (hd' _ hs).comp_sub_const s t
  have hag : EqOn p w (D ∩ J) :=
    gradientCurve_unique hL ℓ (hD.inter hJ) (hc.inter hJc).isPreconnected
      (p := p) (q := w) (fun _ h => hm h.1) (fun s h => hd s h.1)
      (fun s h => hw s h.2) (t₀ := t) ⟨ht, hJt⟩ (by simpa only [w, sub_self] using he)
  let u := D.piecewise p w
  have h₁ : EqOn u p D := piecewise_eqOn D p w
  have h₂ : EqOn u w J := by
    intro s hs
    by_cases hs' : s ∈ D
    · exact (h₁ hs').trans (hag ⟨hs', hs⟩)
    · exact piecewise_eqOn_compl D p w hs'
  have hU : Convex ℝ (D ∪ J) := (hc.isPreconnected.union t ht hJt hJc.isPreconnected).convex
  refine ⟨D ∪ J, u, hD.union hJ, hU, .inl h₀, .inr hJe, ?_, ?_, ?_, ?_⟩
  · rintro s (hs | hs)
    · rw [h₁ hs]
      exact hm hs
    · rw [h₂ hs]
      exact hm' hs
  · rintro s (hs | hs)
    · exact field_agree hD h₁ hd hs
    · exact field_agree hJ h₂ hw hs
  · rw [h₁ h₀, hx]
  · rw [h₂ hJe]
    simpa only [w, add_sub_cancel_left] using hz

end Cutting.Degeneration.Transport

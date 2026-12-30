module

public import Cutting.Degeneration.SmoothInitialData
public import Cutting.Degeneration.VariationPairing
public import Cutting.Degeneration.PropagateSteps

/-!
# Smooth symplectic steps on a sign chart

A step records a *local map* through a given pair of endpoints. Merely
knowing that each pair is joined by a unique integral curve would give
no derivative to which we could apply the pairing calculation.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {b : Model ι κ}

open Filter Topology Set

/-- The derivative of the chart map carries vertical vectors to vertical
vectors and preserves their pairing. -/
def ChartStep (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (t : ℝ)
    (x y : Model ι κ) : Prop :=
  ∃ P : Model ι κ → Model ι κ, P x = y ∧
    (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ P z ∧ P z ∈ domain ι κ ∧
      FieldTransport L ℓ t (writeChart L ℓ z) (writeChart L ℓ (P z))) ∧
    ∀ u v : Model ι κ, u.1 = 0 → v.1 = 0 →
      (fderiv ℝ P x u).1 = 0 ∧ (fderiv ℝ P x v).1 = 0 ∧
      inducedForm L ℓ (P x) ![fderiv ℝ P x u, fderiv ℝ P x v] = inducedForm L ℓ x ![u,v]

theorem ChartStep.trans {r s : ℝ} {x y z : Model ι κ} (h : ChartStep L ℓ r x y)
    (hL : Function.Injective L) (g : ChartStep L ℓ s y z) :
    ChartStep L ℓ (r+s) x z := by
  obtain ⟨P,rfl,he,hpω⟩ := h
  obtain ⟨Q,rfl,hf,hqω⟩ := g
  have hp := he.self_of_nhds.1
  have hq := hf.self_of_nhds.1
  refine ⟨Q ∘ P, rfl, ?_, ?_⟩
  · filter_upwards [he, hp.continuousAt.eventually hf] with w hw hw'
    exact ⟨hw'.1.comp w hw.1, hw'.2.1, hw.2.2.trans hL hw'.2.2⟩
  intro u v hu hv
  obtain ⟨hu',hv',h₁⟩ := hpω u v hu hv
  obtain ⟨hu'',hv'',h₂⟩ := hqω _ _ hu' hv'
  rw [fderiv_comp x (hq.differentiableAt (by simp)) (hp.differentiableAt (by simp))]
  exact ⟨hu'',hv'',h₂.trans h₁⟩

/-- Apply the local smooth-dependence theorem to the actual field.
The variation through an initial vector is the derivative of the same
map that transports the points. -/
theorem localChartStep (hL : Function.Injective L) (ℓ : ι → ℝ)
    (x : Model ι κ) (hx : x ∈ domain ι κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, ∀ t ∈ Ioo (-c) c, ∃ z,
      ChartStep L ℓ t y z ∧ z ∈ domain ι κ ∧
      FieldTransport L ℓ t (writeChart L ℓ y) (writeChart L ℓ z) := by
  have hf : ContDiffOn ℝ ∞ (gradientHamiltonian L ℓ) (domain ι κ) :=
    fun _ hb => (gradientHamiltonian_smooth hL ℓ hb).contDiffWithinAt
  obtain ⟨c,hc,P,hP⟩ := localSmoothODE (domain_open ι κ) hf hx
  have h₀ : 0 ∈ Ioo (-c) c := ⟨neg_lt_zero.mpr hc, hc⟩
  refine ⟨c,hc,?_⟩
  filter_upwards [hP.eventually_nhds] with y hy
  intro t ht
  have he : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (P t) z ∧ P t z ∈ domain ι κ ∧
      FieldTransport L ℓ t (writeChart L ℓ z) (writeChart L ℓ (P t z)) := by
    filter_upwards [hy] with z hz
    exact ⟨(hz.2.1 t ht).2.2, (hz.2.1 t ht).1, Ioo (-c) c, fun s => P s z, isOpen_Ioo,
      convex_Ioo _ _, h₀, ht, fun _ hs => (hz.2.1 _ hs).1, fun s hs => (hz.2.1 s hs).2.1,
      congrArg (writeChart L ℓ) hz.1, rfl⟩
  obtain ⟨hstart,hs,hv⟩ := hy.self_of_nhds
  refine ⟨P t y, ⟨P t,rfl,he,?_⟩, he.self_of_nhds.2⟩
  intro u v hu hv'
  have H := variation_invariant hL ℓ (p := fun s => P s y)
    (u := fun s => fderiv ℝ (P s) y u) (v := fun s => fderiv ℝ (P s) y v)
    (convex_Ioo _ _) (fun _ hj => (hs _ hj).1) (fun j hj => (hs j hj).2.1)
    (hv u).2 (hv v).2 h₀ ht (by rw [(hv u).1, hu]) (by rw [(hv v).1, hv'])
  rwa [hstart, (hv u).1, (hv v).1] at H

/-- Any two times on the trajectory, including the endpoints of the
regular transport segment, are joined by a smooth symplectic step. -/
theorem chartStep_between (hL : Function.Injective L) (ℓ : ι → ℝ)
    {D : Set ℝ} {p : ℝ → Model ι κ} (ho : IsOpen D) (hc : Convex ℝ D)
    (hm : Set.MapsTo p D (domain ι κ))
    (hd : ∀ t ∈ D, HasDerivAt p (gradientHamiltonian L ℓ (p t)) t)
    {r s : ℝ} (hr : r ∈ D) (hs : s ∈ D) :
    ChartStep L ℓ (s-r) (p r) (p s) :=
  propagate_steps hL ℓ (ChartStep L ℓ) (fun h g => h.trans hL g) (localChartStep hL ℓ)
    ho hc hm hd hr hs

end Cutting.Degeneration.Transport

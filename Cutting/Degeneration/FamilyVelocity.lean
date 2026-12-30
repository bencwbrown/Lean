module

public import Cutting.Degeneration.ChartTangent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Velocities independent of the chosen sign chart

A velocity in the ambient coordinates is intrinsic if it arises from
a curve in the family. At a point of a sign chart these velocities
are exactly the image of the chart differential.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)}

/-- A curve only needs to lie in the family near the marked point. -/
def FamilyVelocity (L : Axis κ →L[ℂ] (ι → ℂ)) (a X : Ambient ι κ) : Prop :=
  ∃ p : ℝ → Ambient ι κ, p 0 = a ∧ HasDerivAt p X 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ family L

theorem familyVelocity_iff (hL : Function.Injective L) (ℓ : ι → ℝ) {b : Model ι κ}
    (hb : b ∈ domain ι κ) (X : Ambient ι κ) :
    FamilyVelocity L (writeChart L ℓ b) X ↔ ∃ u, chartTangent L ℓ b u = X := by
  have hw := (((writeChart_smooth L ℓ hb).restrict_scalars ℝ).differentiableAt
    (by simp)).hasFDerivAt
  constructor
  · rintro ⟨p, hp, hd, hm⟩
    obtain ⟨R, hR⟩ := decoder_exists hL
    have hg : p 0 ∈ good ℓ := hp.symm ▸ (write_maps L ℓ hb).2
    have he : writeChart L ℓ ∘ (readChart R ℓ ∘ p) =ᶠ[𝓝 0] p := by
      filter_upwards [hm, hd.continuousAt.eventually ((good_open ℓ).eventually_mem hg)]
        with t ht ht'
      exact write_read hR ⟨ht, ht'⟩
    have hr := ((readChart_smooth R ℓ).restrict_scalars ℝ).differentiable (by simp)
    have hv := (hr (p 0)).hasFDerivAt.comp_hasDerivAt 0 hd
    have h0 : b = (readChart R ℓ ∘ p) 0 := by rw [Function.comp_apply, hp, read_write hR ℓ hb]
    exact ⟨_, (hw.comp_hasDerivAt_of_eq 0 hv h0).unique (hd.congr_of_eventuallyEq he)⟩
  · rintro ⟨u, rfl⟩
    let c : ℝ → Model ι κ := fun t => b + t • u
    have h0 : c 0 = b := by simp [c]
    have hc : HasDerivAt c u 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add b)
    refine ⟨writeChart L ℓ ∘ c, congrArg _ h0, hw.comp_hasDerivAt_of_eq 0 hc h0.symm, ?_⟩
    have hd : c 0 ∈ domain ι κ := h0.symm ▸ hb
    filter_upwards [hc.continuousAt.eventually ((domain_open ι κ).eventually_mem hd)] with t ht
    exact (write_maps L ℓ ht).1

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.ChartStep
public import Cutting.Degeneration.SymplecticExtension
public import Cutting.Degeneration.TransportDerivative

/-!
# Smooth symplectic transport on the family

An ambient representative agrees with the actual flow at every nearby
family point in the patch. Its derivative on family velocities is thus
independent of its values off the family. The symplectic assertion is
on the complex parameter fibres, i.e. for both parameter velocities zero.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {t : ℝ}
  {a a' X Y : Ambient ι κ} {F G : Ambient ι κ → Ambient ι κ}

open Filter Topology


/-- A local representative of the time-t map. We demand smoothness
on a neighbourhood, so it can be composed with arbitrary local lifts. -/
structure SmoothTransportAt (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (t : ℝ)
    (a : Ambient ι κ) (F : Ambient ι κ → Ambient ι κ) : Prop where
  source : a ∈ patch L ℓ
  smooth : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ F x
  flow : ∀ᶠ x in 𝓝 a, x ∈ patch L ℓ → FieldTransport L ℓ t x (F x)

/-- Any single existing trajectory gives a smooth flow on an open
neighbourhood in the family for the same elapsed time. -/
private theorem symplectic_representative (ht : FieldTransport L ℓ t a a')
    (hL : Function.Injective L) :
    ∃ F : Ambient ι κ → Ambient ι κ, F a = a' ∧ SmoothTransportAt L ℓ t a F ∧
      ∀ X Y : Ambient ι κ, FamilyVelocity L a X → FamilyVelocity L a Y →
        X.1 = 0 → Y.1 = 0 →
        FamilyVelocity L (F a) (fderiv ℝ F a X) ∧ (fderiv ℝ F a X).1 = 0 ∧
        flatForm ι κ ![fderiv ℝ F a X, fderiv ℝ F a Y] = flatForm ι κ ![X,Y] := by
  obtain ⟨D,p,ho,hc,h₀,ht,hm,hd,rfl,rfl⟩ := ht
  have h := chartStep_between hL ℓ ho hc hm hd h₀ ht
  rw [sub_zero] at h
  obtain ⟨P,hy,hn,hω⟩ := h
  obtain ⟨R,hR⟩ := decoder_exists hL
  let F := writeChart L ℓ ∘ P ∘ readChart R ℓ
  have hb := hm h₀
  have hs := hn.self_of_nhds
  have he : F (writeChart L ℓ (p 0)) = writeChart L ℓ (p t) := by
    simp only [F, Function.comp_apply, read_write hR ℓ hb, hy]
  have hr : Tendsto (readChart R ℓ) (𝓝 (writeChart L ℓ (p 0))) (𝓝 (p 0)) := by
    simpa only [ContinuousAt, read_write hR ℓ hb] using
      (readChart_smooth R ℓ).continuous.continuousAt (x := writeChart L ℓ (p 0))
  refine ⟨F, he, ⟨write_maps L ℓ hb, ?_, ?_⟩,
    (chart_symplectic_extension hL hR ℓ hb hs.2.1 hs.1 hω).2⟩
  · filter_upwards [hr.eventually hn] with x hx
    exact ((writeChart_smooth L ℓ hx.2.1).restrict_scalars ℝ).comp x
      (hx.1.comp x ((readChart_smooth R ℓ).restrict_scalars ℝ).contDiffAt)
  · filter_upwards [hr.eventually hn] with x hx hx'
    have H := hx.2.2
    rw [write_read hR hx'] at H
    exact H

/-- Smooth dependence at every point from which transport exists. -/
theorem FieldTransport.smooth (ht : FieldTransport L ℓ t a a') (hL : Function.Injective L) :
    ∃ F : Ambient ι κ → Ambient ι κ, F a = a' ∧ SmoothTransportAt L ℓ t a F := by
  obtain ⟨F,he,h,_⟩ := symplectic_representative ht hL
  exact ⟨F,he,h⟩

theorem SmoothTransportAt.spec (hf : SmoothTransportAt L ℓ t a F) :
    FieldTransport L ℓ t a (F a) :=
  hf.flow.self_of_nhds hf.source

/-- The time-reversed map inverts the differential on *all* family
velocities, also when the target lies over zero. -/
theorem SmoothTransportAt.reverse_deriv (hf : SmoothTransportAt L ℓ t a F)
    (hL : Function.Injective L) (hg : SmoothTransportAt L ℓ (-t) (F a) G)
    (hX : FamilyVelocity L a X) : fderiv ℝ G (F a) (fderiv ℝ F a X) = X :=
  transport_fderiv_reverse hL hf.source hf.smooth.self_of_nhds hg.smooth.self_of_nhds
    hf.flow hg.flow hX

/-- Every smooth representative has the same vertical differential
and pulls the target fibre form back to the source fibre form. -/
theorem SmoothTransportAt.symplectic (hf : SmoothTransportAt L ℓ t a F)
    (hL : Function.Injective L) (hX : FamilyVelocity L a X) (hY : FamilyVelocity L a Y)
    (hx : X.1 = 0) (hy : Y.1 = 0) :
    FamilyVelocity L (F a) (fderiv ℝ F a X) ∧ (fderiv ℝ F a X).1 = 0 ∧
    flatForm ι κ ![fderiv ℝ F a X, fderiv ℝ F a Y] = flatForm ι κ ![X,Y] := by
  obtain ⟨G,he,hg,hω⟩ := symplectic_representative hf.spec hL
  have h := hω X Y hX hY hx hy
  have hu {U : Ambient ι κ} (hU : FamilyVelocity L a U) :=
    transport_fderiv_unique hL hf.source hg.smooth.self_of_nhds
      hf.smooth.self_of_nhds hg.flow hf.flow hU
  rwa [he, hu hX, hu hY] at h

end Cutting.Degeneration.Transport

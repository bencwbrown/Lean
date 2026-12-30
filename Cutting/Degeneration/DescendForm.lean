module

public import Cutting.Degeneration.DetectForm
public import Cutting.Degeneration.JointLifts

/-!
# Descent of the transport identity

Apply the defining pullback equation for the central form to the
transported parametrisation of the level. Its projected coordinates
are precisely those of the original parametrisation in the transported
atlas. This comparison uses no formula for the chart form.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Hopf

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ}
variable {P : JointOrbit L ℓ d 0 ≃ₜ Projectivization ℂ (V (Option κ))}
  {Ω : Option (Option κ) → (Option κ → ℂ) → (Option κ → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}

/-- Pulling back the central reduced form by the quotient transport
satisfies the defining reduction identity at parameter one. -/
theorem Represents.transport (hΩ : Represents P Ω)
    (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    Represents ((reducedEndpoint hL h).trans P) Ω := by
  intro f x hf i hi u v
  obtain ⟨hg,hp⟩ := regularEndpoint_pullback hL h f hf
  rw [Homeomorph.trans_apply, reducedEndpoint_mk] at hi
  exact (hp u v).symm.trans (hΩ (regularEndpoint hL h ∘ f) x hg i hi u v)

/-- The reverse time map gives the converse, including for test maps
whose base point lies on the outer edge of the central level. -/
theorem Represents.transport_iff (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    Represents ((reducedEndpoint hL h).trans P) Ω ↔ Represents P Ω := by
  refine ⟨?_, fun hΩ => hΩ.transport hL h⟩
  intro hΩ f x hf i hi u v
  let g := (regularEndpoint hL h).symm ∘ f
  obtain ⟨hg,hp⟩ := regularTransport_pullback hL h ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ f hf
  have he (y) : ((reducedEndpoint hL h).trans P) (jointMk (g y)) = P (jointMk (f y)) := by
    rw [Homeomorph.trans_apply, show g y = (regularEndpoint hL h).symm (f y) from rfl, ← reducedEndpoint_symm_mk,
      Homeomorph.apply_symm_apply]
  have hs := hΩ g x hg i (by rwa [he]) u v
  dsimp only at hs
  simp only [he] at hs
  exact (hp u v).symm.trans hs

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.FamilyVelocity
public import Cutting.Degeneration.FieldTransport
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Derivatives of ambient extensions of transport

The ambient extension need only agree with the flow on the family.
Testing along curves in the family gives an intrinsic derivative on
family velocities. Applying the same argument to the composite with
the reverse flow proves that the two derivatives are inverse there.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {t : ℝ}
  {a X : Ambient ι κ} {F G : Ambient ι κ → Ambient ι κ}

/-- To compare derivatives on family velocities it suffices to compare
values at nearby points of the family in the same patch. -/
theorem FamilyVelocity.fderiv_eq (hX : FamilyVelocity L a X) (ha : a ∈ patch L ℓ)
    (hf : ContDiffAt ℝ ∞ F a) (hg : ContDiffAt ℝ ∞ G a)
    (he : ∀ᶠ x in 𝓝 a, x ∈ patch L ℓ → F x = G x) :
    fderiv ℝ F a X = fderiv ℝ G a X := by
  obtain ⟨p, rfl, hd, hm⟩ := hX
  have hp : G ∘ p =ᶠ[𝓝 0] F ∘ p := by
    filter_upwards [hm, hd.continuousAt.eventually ((good_open ℓ).eventually_mem ha.2),
      hd.continuousAt.eventually he] with r hr hgood hr'
    exact (hr' ⟨hr, hgood⟩).symm
  have h₁ := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  have h₂ := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  exact (h₁.congr_of_eventuallyEq hp).unique h₂

theorem FieldTransport.target_patch {a' : Ambient ι κ} (ht : FieldTransport L ℓ t a a') :
    a' ∈ patch L ℓ := by
  obtain ⟨D, p, -, -, -, hr, hp, -, -, h₁⟩ := ht
  rw [← h₁]
  exact write_maps L ℓ (hp hr)

/-- Nearby transport takes curves in the family to curves in the family. -/
theorem transport_fderiv_velocity (ha : a ∈ patch L ℓ) (hf : ContDiffAt ℝ ∞ F a)
    (hF : ∀ᶠ x in 𝓝 a, x ∈ patch L ℓ → FieldTransport L ℓ t x (F x))
    (hX : FamilyVelocity L a X) :
    FamilyVelocity L (F a) (fderiv ℝ F a X) := by
  obtain ⟨p, rfl, hd, hm⟩ := hX
  refine ⟨F ∘ p, rfl, (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd, ?_⟩
  filter_upwards [hm, hd.continuousAt.eventually ((good_open ℓ).eventually_mem ha.2),
    hd.continuousAt.eventually hF] with r hr hgood hr'
  exact (hr' ⟨hr, hgood⟩).target_patch.1

/-- On family velocities the derivative is independent of the smooth
extension used to calculate it. -/
theorem transport_fderiv_unique (hL : Function.Injective L) (ha : a ∈ patch L ℓ)
    (hf : ContDiffAt ℝ ∞ F a) (hg : ContDiffAt ℝ ∞ G a)
    (hF : ∀ᶠ x in 𝓝 a, x ∈ patch L ℓ → FieldTransport L ℓ t x (F x))
    (hG : ∀ᶠ x in 𝓝 a, x ∈ patch L ℓ → FieldTransport L ℓ t x (G x))
    (hX : FamilyVelocity L a X) :
    fderiv ℝ F a X = fderiv ℝ G a X := by
  apply hX.fderiv_eq ha hf hg
  filter_upwards [hF, hG] with x hx hy h
  exact (hx h).unique hL (hy h)

/-- The differential of reverse transport recovers every initial
family velocity. The time may have either sign. -/
theorem transport_fderiv_reverse (hL : Function.Injective L) (ha : a ∈ patch L ℓ)
    (hf : ContDiffAt ℝ ∞ F a) (hg : ContDiffAt ℝ ∞ G (F a))
    (hF : ∀ᶠ x in 𝓝 a, x ∈ patch L ℓ → FieldTransport L ℓ t x (F x))
    (hG : ∀ᶠ x in 𝓝 (F a), x ∈ patch L ℓ → FieldTransport L ℓ (-t) x (G x))
    (hX : FamilyVelocity L a X) :
    fderiv ℝ G (F a) (fderiv ℝ F a X) = X := by
  have he : ∀ᶠ x in 𝓝 a, x ∈ patch L ℓ → (G ∘ F) x = id x := by
    filter_upwards [hF, hf.continuousAt.eventually hG] with x hx hy h
    have ht := hx h
    exact (hy ht.target_patch).unique hL ht.reverse
  have hd := hX.fderiv_eq ha (hg.comp a hf) contDiffAt_id he
  rw [fderiv_comp a (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
    fderiv_id] at hd
  exact hd

end Cutting.Degeneration.Transport

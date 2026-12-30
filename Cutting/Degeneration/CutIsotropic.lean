module

public import Cutting.Degeneration.CutRadical
import Mathlib.Tactic.Ring

/-!
# The compact gauge plane is isotropic

On each complex coordinate two compact gauge velocities are real
multiples of the same angular vector. Thus the whole compact gauge
plane lies in the linearised moment level.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ κ : Type} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {W : σ → ι → ℤ} {ℓ : ι → ℝ} {d t : ℝ}
variable {p b v : Ambient ι κ}

theorem gauge_isotropic (hb : b ∈ gaugePlane W p) (hv : v ∈ gaugePlane W p) :
    flatForm ι κ ![b,v] = 0 := by
  obtain ⟨r, c, _, rfl⟩ := hb
  obtain ⟨s, d, _, rfl⟩ := hv
  have h (z : ℂ) (a b : ℝ) :
      planeDet (Complex.I * (a : ℂ) * z) (Complex.I * (b : ℂ) * z) = 0 := by
    simp [planeDet]
    ring
  have he (a b : ℝ) :
      Complex.I * (a : ℂ) - Complex.I * (b : ℂ) = Complex.I * ((a - b : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, mul_sub]
  rw [flatForm_apply]
  simp only [gaugeVelocity, weightVelocity, Pi.smul_apply, smul_eq_mul, he, h]
  simp [planeDet]

/-- Every infinitesimal gauge direction is a tangent vector, including
on the regular part of the central fibre. -/
theorem gauge_tangent (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hp : p ∈ levelAt L ℓ d t) (hg : b ∈ gaugePlane W p) : ReducedTangent L W p b := by
  refine ⟨?_, ?_, fun _ hw => gauge_isotropic hg hw⟩
  · obtain ⟨r, c, _, rfl⟩ := hg
    obtain ⟨R, hR⟩ := decoder_exists hL
    have hpatch := joint_subset_patch h hp.1
    have hb : readChart R ℓ p ∈ domain ι κ := hpatch.2
    obtain ⟨w, _, hw⟩ := weightVelocity_lift L ℓ hb (fun i => Complex.I * (r i : ℂ))
      (Complex.I * (c : ℂ)) (Complex.I * (c : ℂ))
    have ha := familyVelocity_iff hL ℓ hb (gaugeVelocity p r c)
    rw [write_read hR hpatch] at ha hw
    exact ha.mpr ⟨w, hw⟩
  · obtain ⟨r, c, _, rfl⟩ := hg
    rfl

/-- A description of the radical without first assuming tangency. -/
theorem cut_radical_iff (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hp : p ∈ levelAt L ℓ d t) :
    (ReducedTangent L W p v ∧ ∀ w, ReducedTangent L W p w → flatForm ι κ ![v,w] = 0) ↔
      v ∈ gaugePlane W p := by
  refine ⟨fun hv => (cut_radical hL h hp hv.1).mp hv.2, fun hg => ?_⟩
  have ht := gauge_tangent hL h hp hg
  exact ⟨ht, (cut_radical hL h hp ht).mpr hg⟩

end Cutting.Degeneration.Transport

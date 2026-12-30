module

public import Cutting.Degeneration.JointProjective

/-!
# Freeness on both full joint levels

The positive radius rules out stabilisers of the cutting phase on the
last central level. Each pair then has a nonzero entry that detects its
own phase. Equivariance transports freeness back to the original level.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Hopf

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ} {c : ι → ℂ}

/-- At zero the common phase acts freely even if the decoded q vanishes.
The surviving member of each pair detects its pair phase. -/
theorem central_joint_free (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) (a : levelAt L ℓ d 0)
    {r : ι → ℂ} {γ : ℂ} (hr : ∀ i, Complex.normSq (r i) = 1)
    (hγ : Complex.normSq γ = 1) (he : rotateAmbient κ r γ γ a.val = a.val) :
    γ = 1 ∧ ∀ i, r i = 1 := by
  have hfix : γ • jointCoords hL a.val = jointCoords hL a.val :=
    (jointCoords_rotate hL hr γ a.val).symm.trans (congrArg (jointCoords hL) he)
  have hone : γ = 1 := by
    apply level_action_free (sub_pos.mpr h.1) (levelHomeo (Option κ) h hc
      (jointForget hL h haxis a))
    change γ • radialProduct (Option κ) h.2 hc (jointCoords hL a.val) =
      radialProduct (Option κ) h.2 hc (jointCoords hL a.val)
    rw [← radialProduct_equivariant (κ := Option κ) h.2 hc hγ, hfix]
  refine ⟨hone, fun i => ?_⟩
  have hn := (joint_subset_patch h a.property.1).2 i
  rw [hone] at he
  by_cases hi : 0 < ℓ i
  · rw [chosen, ite_eq_left hi] at hn
    have hz : r i * a.val.2.1 i = a.val.2.1 i :=
      congrArg (fun b : Ambient ι κ => b.2.1 i) he
    exact mul_right_cancel₀ hn (hz.trans (one_mul _).symm)
  · rw [chosen, ite_eq_right hi] at hn
    have hw : 1 / r i * a.val.2.2.1 i = a.val.2.2.1 i :=
      congrArg (fun b : Ambient ι κ => b.2.2.1 i) he
    rw [one_div] at hw
    exact inv_eq_one.mp (mul_right_cancel₀ hn (hw.trans (one_mul _).symm))

/-- A stabiliser of an original point also fixes its endpoint. -/
theorem original_joint_free (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) (a : levelAt L ℓ d 1)
    {r : ι → ℂ} {γ : ℂ} (hr : ∀ i, Complex.normSq (r i) = 1)
    (hγ : Complex.normSq γ = 1) (he : rotateAmbient κ r γ γ a.val = a.val) :
    γ = 1 ∧ ∀ i, r i = 1 := by
  apply central_joint_free hL h haxis hc (regularEndpoint hL h a) hr hγ
  have hfix : rotateLevel hr hγ hγ a = a := Subtype.ext he
  have hmap := regularTransport_rotate hL h ⟨zero_le_one, le_rfl⟩
    ⟨le_rfl, zero_le_one⟩ hr hγ hγ a
  rw [hfix] at hmap
  exact congrArg Subtype.val hmap.symm

end Cutting.Degeneration.Transport

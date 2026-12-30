module

public import Cutting.Degeneration.HopfOrbit
public import Cutting.Degeneration.RegularTransport

/-!
# Coordinates for the first stage of the full central quotient

At parameter zero the axis decoder recovers (q,0) from the products.
Pair rotations disappear from these coordinates. The remaining circle
acts on q, y and all U by the same scalar. In the projective model we
index y by none and the coordinates of U by some.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ} {c : ι → ℂ}

/-- Decode q, retain the auxiliary variable and the transverse vector. -/
def jointCoords (hL : Function.Injective L) (a : Ambient ι κ) : V (Option κ) :=
  (((decoder_exists hL).choose (products a)).1, fun j => j.elim a.2.2.2.2 a.2.2.2.1)

theorem jointCoords_smooth (hL : Function.Injective L) :
    ContDiff ℝ ∞ (jointCoords hL) := by
  have h := ((decoder_exists hL).choose.contDiff.comp (products_smooth (κ := κ))).restrict_scalars ℝ
  refine h.fst.prodMk (contDiff_pi.mpr ?_)
  intro j
  cases j with
  | none => exact contDiff_snd.snd.snd.snd
  | some j => exact contDiff_pi.mp (show ContDiff ℝ ∞ (fun a : Ambient ι κ => a.2.2.2.1) from
      contDiff_snd.snd.snd.fst) j

theorem jointCoords_product (hL : Function.Injective L) (haxis : L (1,0) = c)
    (a : levelAt L ℓ d 0) (i : ι) :
    a.val.2.1 i * a.val.2.2.1 i = c i * (jointCoords hL a.val).1 := by
  let R := (decoder_exists hL).choose
  obtain ⟨hp,hv⟩ := recover (decoder_exists hL).choose_spec a.property.1.1
  have ht : a.val.1 = 0 := a.property.2.trans Complex.ofReal_zero
  rw [ht, sub_zero, one_smul, zero_smul] at hv
  have he : R (products a.val) = (jointCoords hL a.val).1 • ((1,0) : Axis κ) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, smul_eq_mul, mul_one]
      rfl
    · rw [Prod.smul_snd, smul_zero]
      exact hv
  change products a.val i = _
  exact (congrFun (hp.trans (congrArg L he)) i).trans (by
    rw [map_smul, haxis, Pi.smul_apply, smul_eq_mul, mul_comm])

theorem jointCoords_rotate (hL : Function.Injective L) {r : ι → ℂ}
    (hr : ∀ i, Complex.normSq (r i) = 1) (γ : ℂ) (a : Ambient ι κ) :
    jointCoords hL (rotateAmbient κ r γ γ a) = γ • jointCoords hL a := by
  have hp : products (rotateAmbient κ r γ γ a) = γ • products a := by
    funext i
    have hn : r i ≠ 0 := fun hz => one_ne_zero ((hr i).symm.trans (Complex.normSq_eq_zero.mpr hz))
    change r i * a.2.1 i * (γ / r i * a.2.2.1 i) = γ * (a.2.1 i * a.2.2.1 i)
    rw [mul_mul_mul_comm, mul_div_cancel₀ _ hn]
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp only [jointCoords, hp, map_smul, Prod.smul_fst]
  · cases j <;> rfl

end Cutting.Degeneration.Transport

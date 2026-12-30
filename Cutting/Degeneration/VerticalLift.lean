module

public import Cutting.Degeneration.TransportChart
public import Cutting.Degeneration.JointRank
import Mathlib.Tactic.Ring

/-!
# Vertical infinitesimal actions in the sign chart

For velocities r of the pairs, c of the products and d of the auxiliary
coordinate, the infinitesimal weights are (r, c-r, c, d) on (z,w,U,y).
The lift uses only the chosen nonzero entries of the pairs. It works
also on the central face where the products vanish.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def weightVelocity (a : Ambient ι κ) (r : ι → ℂ) (c d : ℂ) : Ambient ι κ :=
  (0, fun i => r i * a.2.1 i, fun i => (c - r i) * a.2.2.1 i,
    c • a.2.2.2.1, d * a.2.2.2.2)

private theorem pair_weight {z w dz dw r c : ℂ} (hp : z * dw + w * dz = c * (z * w))
    (h : z ≠ 0 ∧ dz = r * z ∨ w ≠ 0 ∧ dw = (c-r) * w) :
    dz = r * z ∧ dw = (c-r) * w := by
  rcases h with ⟨hz, rfl⟩ | ⟨hw, rfl⟩
  · refine ⟨rfl, mul_left_cancel₀ hz ?_⟩
    rw [eq_sub_iff_add_eq.mpr hp]
    ring
  · refine ⟨mul_left_cancel₀ hw ?_, rfl⟩
    rw [add_comm] at hp
    rw [eq_sub_iff_add_eq.mpr hp]
    ring

set_option maxHeartbeats 900000 in
/-- Infinitesimal complex scalings admit a vertical lift through every
point of the sign chart. Imaginary weights give the circle generators. -/
theorem weightVelocity_lift (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) {b : Model ι κ}
    (hb : b ∈ domain ι κ) (r : ι → ℂ) (c d : ℂ) :
    ∃ w : Model ι κ, w.1 = 0 ∧ fderiv ℝ (writeChart L ℓ) b w =
      weightVelocity (writeChart L ℓ b) r c d := by
  let a := writeChart L ℓ b
  let du := fun i => if 0 < ℓ i then r i * b.2.1 i else (c - r i) * b.2.1 i
  let w : Model ι κ := (0, du, c • b.2.2.1, d * b.2.2.2)
  let X := fderiv ℝ (writeChart L ℓ) b w
  have h := (((writeChart_smooth L ℓ hb).restrict_scalars ℝ).differentiableAt
    (by simp)).hasFDerivAt
  have hz := hasFDerivAt_pi'.mp h.snd.fst
  have hw := hasFDerivAt_pi'.mp h.snd.snd.fst
  have hI := hasFDerivAt_id (𝕜 := ℝ) b
  have hu := hasFDerivAt_pi'.mp hI.snd.fst
  have hQ := hI.snd.snd.fst.fst.prodMk (hI.fst.smul hI.snd.snd.fst.snd)
  have hL := hasFDerivAt_pi'.mp ((L.restrictScalars ℝ).hasFDerivAt.comp b hQ)
  have hp (i : ι) :
      a.2.1 i * X.2.2.1 i + a.2.2.1 i * X.2.1 i = c * (a.2.1 i * a.2.2.1 i) := by
    have he : (fun x => (writeChart L ℓ x).2.1 i * (writeChart L ℓ x).2.2.1 i) =ᶠ[𝓝 b]
        (fun x => L (axisPoint x) i) := by
      filter_upwards [(domain_open ι κ).mem_nhds hb] with x hx
      exact congrFun (chart_products L ℓ hx) i
    have hvel := DFunLike.congr_fun
      (((hz i).mul (hw i)).unique ((hL i).congr_of_eventuallyEq he)) w
    change a.2.1 i * X.2.2.1 i + a.2.2.1 i * X.2.1 i =
      L (c * b.2.2.1.1, b.1 • (c • b.2.2.1.2) + (0 : ℂ) • b.2.2.1.2) i at hvel
    rw [hvel, zero_smul, add_zero, smul_comm b.1 c]
    change L (c • axisPoint b) i = c * products a i
    rw [map_smul, chart_products L ℓ hb]
    rfl
  have hpairs (i : ι) : X.2.1 i = r i * a.2.1 i ∧ X.2.2.1 i = (c - r i) * a.2.2.1 i := by
    apply pair_weight (hp i)
    by_cases hi : 0 < ℓ i
    · have he : (fun x => (writeChart L ℓ x).2.1 i) = (fun x => x.2.1 i) := by
        funext x
        simp [writeChart, hi]
      have hv : X.2.1 i = du i := DFunLike.congr_fun
        ((hz i).unique ((hu i).congr_of_eventuallyEq (EventuallyEq.of_eq he))) w
      have ha : a.2.1 i = b.2.1 i := congrFun he b
      exact Or.inl ⟨ha ▸ hb i, by rw [hv, ha, show du i = _ from ite_eq_left hi]⟩
    · have he : (fun x => (writeChart L ℓ x).2.2.1 i) = (fun x => x.2.1 i) := by
        funext x
        simp [writeChart, hi]
      have hv : X.2.2.1 i = du i := DFunLike.congr_fun
        ((hw i).unique ((hu i).congr_of_eventuallyEq (EventuallyEq.of_eq he))) w
      have ha : a.2.2.1 i = b.2.1 i := congrFun he b
      exact Or.inr ⟨ha ▸ hb i, by rw [hv, ha, show du i = _ from ite_eq_right hi]⟩
  refine ⟨w, rfl, Prod.ext (DFunLike.congr_fun (h.fst.unique hI.fst) w)
    (Prod.ext (funext fun i => (hpairs i).1) (Prod.ext (funext fun i => (hpairs i).2)
      (Prod.ext ?_ (DFunLike.congr_fun (h.snd.snd.snd.snd.unique hI.snd.snd.snd) w))))⟩
  have hU := DFunLike.congr_fun (h.snd.snd.snd.fst.unique
    ((hI.fst.const_sub 1).smul hI.snd.snd.fst.snd)) w
  change X.2.2.2.1 = (1 - b.1) • (c • b.2.2.1.2) + (-(0 : ℂ)) • b.2.2.1.2 at hU
  change X.2.2.2.1 = c • ((1 - b.1) • b.2.2.1.2)
  rw [hU, neg_zero, zero_smul, add_zero, smul_comm]

end Cutting.Degeneration.Transport

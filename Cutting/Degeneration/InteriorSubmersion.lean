module

public import Cutting.Degeneration.CentralVelocity
public import Cutting.Degeneration.CentralInterior
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Varying all moments on the central open orbit

One can prescribe the velocities of y and U before correcting the
cutting moment. The correction must now leave all these velocities
alone. A radial variation of the products alone has strictly positive
cost wherever the axis is nonzero.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d s t T : ℝ}
variable {p : Ambient ι κ}


def interiorMap (L : Axis κ →L[ℂ] (ι → ℂ)) (x : Graph ι κ) :=
  (systemMap L x, tailMoment x.1)

theorem interiorMap_smooth (L : Axis κ →L[ℂ] (ι → ℂ)) :
    ContDiff ℝ ∞ (interiorMap L) :=
  (systemMap_smooth L).prodMk ((tailMoment_smooth ι κ).comp contDiff_fst)

theorem interiorMap_deriv (L : Axis κ →L[ℂ] (ι → ℂ)) (x v : Graph ι κ) :
    fderiv ℝ (interiorMap L) x v =
      (differential L x v,fderiv ℝ tailMoment x.1 v.1) := by
  have hs := ((systemMap_smooth L).differentiable (by simp) x).hasFDerivAt
  have ht := ((tailMoment_smooth ι κ).differentiable (by simp) x.1).hasFDerivAt
  have hd := hs.prodMk (ht.comp x (hasFDerivAt_id (𝕜 := ℝ) x).fst)
  rw [← systemMap_fderiv]
  erw [hd.fderiv]
  rfl

private theorem dot_lift {z : ℂ} (hz : z ≠ 0) (m : ℝ) : ∃ v : ℂ, dot z v = m := by
  refine ⟨(m : ℂ) / star z, ?_⟩
  rw [dot, mul_div_cancel₀ _ (star_ne_zero.mpr hz), Complex.ofReal_re]

variable {x : Graph ι κ}

private theorem prescribe_tail (hx : x.1 ∈ centralInterior L A d)
    (p : ι → ℂ) (b : κ → ℂ) (m : ι → ℝ) (t : ℂ) (k : Option κ → ℝ) :
    ∃ v : Graph ι κ, ∃ c : ℝ, fderiv ℝ (interiorMap L) x v = (((p,b,m,c),t),k) := by
  have ht : x.1.1 = 0 := by simpa using hx.1.1.2
  let dv := b + t • (x.2.2 + x.1.2.2.2.1)
  let db : Axis κ := (0,dv)
  choose dz dw he hm using fun i => pair_lift (active_pair hx.2.1 hx.1.1.1 i)
    (p i + L db i) (m i)
  obtain ⟨dy,hy⟩ := dot_lift hx.2.2.2.1 (k none)
  choose dU hU using fun j => dot_lift (hx.2.2.2.2 j) (k (some j))
  let v : Graph ι κ := ((t,dz,dw,dU,dy),db)
  refine ⟨v,amountVelocity x.1 v.1,?_⟩
  rw [interiorMap_deriv]
  refine Prod.ext (Prod.ext (Prod.ext (funext fun i => ?_)
    (Prod.ext ?_ (Prod.ext (funext hm) rfl))) rfl) (funext fun j => ?_)
  · change x.1.2.1 i * dw i + x.1.2.2.1 i * dz i - L db i = p i
    rw [add_comm, he i, add_sub_cancel_right]
  · change dv - (x.1.1 • (dv + dU) + t • (x.2.2 + x.1.2.2.2.1)) = b
    rw [ht,zero_smul,zero_add]
    exact add_sub_cancel_right _ _
  · change fderiv ℝ tailMoment x.1 v.1 j = k j
    cases j with
    | none => rw [tailMoment_fderiv_none]; exact hy
    | some j => rw [tailMoment_fderiv_some]; exact hU j

private theorem radial_correction [Nonempty ι] (hx : x.1 ∈ centralInterior L A d)
    (he : products x.1 = L x.2) (ht : link x = 0) :
    ∃ v : Graph ι κ, ∃ r > (0 : ℝ), fderiv ℝ (interiorMap L) x v = (((0,0,0,r),0),0) := by
  choose dz dw hp hm hw using fun i => pair_radial (active_pair hx.2.1 hx.1.1.1 i)
  let v : Graph ι κ := ((0,dz,dw,0,0),x.2)
  let r := ∑ i, speed (x.1.2.1 i) (x.1.2.2.1 i)
  have hr : 0 < r := Finset.sum_pos (fun i _ => speed_pos (hx.2.2.1 i)) Finset.univ_nonempty
  have hz : x.1.1 = 0 := by simpa using hx.1.1.2
  refine ⟨v,r,hr,?_⟩
  rw [interiorMap_deriv]
  refine Prod.ext (Prod.ext (Prod.ext (funext fun i => ?_)
    (Prod.ext ?_ (Prod.ext (funext hm) ?_))) rfl) (funext fun j => ?_)
  · change x.1.2.1 i * dw i + x.1.2.2.1 i * dz i - L x.2 i = 0
    rw [add_comm, hp i, ← he]
    exact sub_self _
  · change x.2.2 - (x.1.1 • (x.2.2 + (0 : κ → ℂ)) +
        (0 : ℂ) • (x.2.2 + x.1.2.2.2.1)) = 0
    simpa only [link,hz,zero_smul,zero_add] using ht
  · change amountVelocity x.1 v.1 = r
    simp only [amountVelocity, v, hw, r]
    simp [dot]
  · change fderiv ℝ tailMoment x.1 v.1 j = 0
    cases j with
    | none => rw [tailMoment_fderiv_none]; simp [v,dot]
    | some j => rw [tailMoment_fderiv_some]; simp [v,dot]

theorem interiorMap_surjective [Nonempty ι] (hx : x.1 ∈ centralInterior L A d)
    (he : products x.1 = L x.2) (ht : link x = 0) :
    Function.Surjective (fderiv ℝ (interiorMap L) x) := by
  rintro ⟨⟨⟨p,b,m,r⟩,t⟩,k⟩
  obtain ⟨u,c,hu⟩ := prescribe_tail hx p b m t k
  obtain ⟨v,s,hs,hv⟩ := radial_correction hx he ht
  refine ⟨u + ((r-c)/s) • v, ?_⟩
  rw [map_add,map_smul,hu,hv]
  simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,smul_eq_mul,
    div_mul_cancel₀ _ hs.ne',add_sub_cancel]

end Cutting.Degeneration.Transport

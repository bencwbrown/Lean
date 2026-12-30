module

public import Cutting.Degeneration.RegularTail
public import Cutting.Degeneration.FieldComposition
import Mathlib.Tactic.Ring

/-!
# Joint continuity in initial condition and remaining time

Freeze one time t and use the continuous map into that fibre.
A single local Picard solution map in the sign chart then handles
nearby times and starting points, also when t is an endpoint.
-/

@[expose] public noncomputable section

open Filter Topology Set Metric
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)}
variable (hL : Function.Injective L) (d : ℝ)

theorem regularPaths_between (x : regularLocus L d 1) {t r : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    FieldTransport L (balance x.val) (t-r) (regularPaths hL d t x) (regularPaths hL d r x) := by
  have h := (regular_curve_exists hL d x).choose_spec.2
  rw [show t-r = -(1-t)+(1-r) by ring]
  exact (h t ht).1.reverse.trans hL (h r hr).1

private theorem path_in_patch (x : regularLocus L d 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {ℓ : ι → ℝ} (he : ∀ i, 0 < balance x.val i ↔ 0 < ℓ i) :
    regularPaths hL d t x ∈ patch L ℓ := by
  obtain ⟨_,p,_,_,_,hu,hm,_,_,hw⟩ :=
    fieldTransport_signs he ((regular_curve_exists hL d x).choose_spec.2 t ht).1
  rw [← show writeChart L ℓ (p (1-t)) = regularPaths hL d t x from hw]
  exact write_maps L ℓ (hm hu)

theorem regularPaths_joint :
    ContinuousOn (fun z : ℝ × regularLocus L d 1 => regularPaths hL d z.1 z.2)
      (Icc 0 1 ×ˢ univ) := by
  rintro ⟨t,x⟩ hx
  have ht : t ∈ Icc (0 : ℝ) 1 := hx.1
  let ℓ := balance x.val
  obtain ⟨R,hR⟩ := decoder_exists hL
  let b := readChart R ℓ ∘ regularPaths hL d t
  have hb : Continuous b :=
    (readChart_smooth R ℓ).continuous.comp (regularPaths_continuous hL d t ht)
  have hb' : b x ∈ domain ι κ := (path_in_patch hL d x ht (ℓ := ℓ) (fun _ => Iff.rfl)).2
  obtain ⟨δ,P,hδ,hP,hm,hsol⟩ := localContinuousGradientCurves hL ℓ hb'
  let U := ball (b x) δ ×ˢ Ioo (-δ) δ
  let A := fun z : ℝ × regularLocus L d 1 => (b z.2,t-z.1)
  have hA : Continuous A := (hb.comp continuous_snd).prodMk (continuous_const.sub continuous_fst)
  have hxU : A (t,x) ∈ U :=
    ⟨mem_ball_self hδ, by change t-t ∈ Ioo (-δ) δ; rw [sub_self]; exact ⟨neg_lt_zero.mpr hδ,hδ⟩⟩
  have hn : U ∈ 𝓝 (A (t,x)) := (isOpen_ball.prod isOpen_Ioo).mem_nhds hxU
  have hp : ContinuousAt (writeChart L ℓ ∘ P ∘ A) (t,x) :=
    (writeChart_smooth L ℓ (hm hxU)).continuousAt.comp (f := P ∘ A)
      ((hP.continuousAt hn).comp hA.continuousAt)
  refine hp.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
  have hs : ∀ᶠ z : ℝ × regularLocus L d 1 in 𝓝 (t,x),
      ∀ i, 0 < balance z.2.val i ↔ 0 < ℓ i :=
    (continuous_subtypeVal.comp continuous_snd).continuousAt.eventually
      (eventually_signs x.property.2.2)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hs,
    mem_nhdsWithin_of_mem_nhds (hA.continuousAt.preimage_mem_nhds hn)] with z hz hsign hU
  have hv : b z.2 ∈ ball (b x) δ := hU.1
  apply (fieldTransport_signs hsign (regularPaths_between hL d z.2 ht hz.1)).unique hL
  refine ⟨Ioo (-δ) δ,fun u => P (b z.2,u),isOpen_Ioo,convex_Ioo _ _,
    ⟨neg_lt_zero.mpr hδ,hδ⟩,hU.2,fun _ hu => hm ⟨hv,hu⟩,(hsol _ hv).2,?_,rfl⟩
  exact (congrArg (writeChart L ℓ) (hsol _ hv).1).trans
    (write_read hR (path_in_patch hL d z.2 ht hsign))

end Cutting.Degeneration.Transport

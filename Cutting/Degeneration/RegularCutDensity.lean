module

public import Cutting.Degeneration.CutOrbit
import Cutting.Degeneration.PhaseRay
import Cutting.Degeneration.PairBlend
import Mathlib.Tactic.Ring

/-!
# Density of regular source levels

At time one all transverse coordinates vanish. Move the balance a small
fraction s towards a fixed regular value, and multiply every product by
1−s. Keep the phases fixed. The w-moments lie below the chord joining
their initial values to those at the target core point. This leaves
strictly positive room for the auxiliary coordinate at every s > 0.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Filter Set Topology Cutting.Hypertoric

variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ}

private theorem leaves_walls (ℓ r : ι → ℝ) (hr : ∀ i, r i ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, ((1-s) • ℓ + s • r) i ≠ 0 := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : ℓ i = 0
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [hi] using mul_ne_zero (show 0 < s from hs).ne' (hr i)
  have hc : Continuous (fun s : ℝ => ((1-s) • ℓ + s • r) i) := by fun_prop
  exact (hc.continuousAt.tendsto.eventually_ne (by simpa using hi)).filter_mono
    nhdsWithin_le_nhds

omit [Fintype κ] in
private theorem blended_pairs (p : Ambient ι κ) (r : ι → ℝ) :
    ∃ (z w : ℝ → ι → ℂ),
      z 0 = p.2.1 ∧ w 0 = p.2.2.1 ∧ Continuous z ∧ Continuous w ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        (fun i => z s i * w s i) = ((1-s : ℝ) : ℂ) • products p ∧
        (fun i => coordMoment (z s i) - coordMoment (w s i)) =
          (1-s) • balance p + s • r ∧
        (∑ i, coordMoment (w s i)) ≤
          (1-s) * (∑ i, coordMoment (p.2.2.1 i)) + s * realSlack r := by
  choose a b ha hb ha₀ hb₀ h using fun i => pair_blend (p.2.1 i) (p.2.2.1 i) (r i)
  refine ⟨fun s i => phaseRay (p.2.1 i) (a i s),fun s i => phaseRay (p.2.2.1 i) (b i s),
    ?_,?_,continuous_pi fun i => (phaseRay_continuous _).comp (ha i),
    continuous_pi fun i => (phaseRay_continuous _).comp (hb i),?_⟩
  · exact funext fun i => by simp [ha₀,phaseRay_initial]
  · exact funext fun i => by simp [hb₀,phaseRay_initial]
  intro s hs
  refine ⟨funext fun i => ?_,funext fun i => ?_,?_⟩
  · obtain ⟨h1,h2,_,hm,_⟩ := h i s hs
    exact phaseRay_mul _ _ h1 h2 (sub_nonneg.mpr hs.2) hm
  · obtain ⟨h1,h2,hb',_⟩ := h i s hs
    rw [phaseRay_moment _ h1,phaseRay_moment _ h2]
    exact hb'
  · rw [realSlack,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨_,h2,_,_,he⟩ := h i s hs
    rw [phaseRay_moment _ h2]
    exact he

/-- The perturbed source point keeps every existing phase, with strictly
positive auxiliary moment away from the initial point. -/
theorem regular_source_arc (hA : Convex ℝ A) {r : ι → ℝ} (hr : r ∈ A)
    (hreg : RegularLevel r d) {p : Ambient ι κ} (hp : p ∈ cutLocus L A d 1) :
    ∃ f : ℝ → Ambient ι κ, Continuous f ∧ f 0 = p ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      f s ∈ cutLocus L A d 1 ∧ RegularLevel (balance (f s)) d ∧
      balance (f s) = (1-s) • balance p + s • r ∧ 0 < coordMoment (f s).2.2.2.2 := by
  obtain ⟨v,hprod,hu⟩ := hp.1.1.1
  have ht : p.1 = 1 := by simpa using hp.1.2
  have hU : p.2.2.2.1 = 0 := by simpa [ht] using hu.symm
  have hd : (∑ i, coordMoment (p.2.2.1 i)) + coordMoment p.2.2.2.2 = d := by
    simpa [amount,hU] using hp.1.1.2.2
  obtain ⟨z,w,hz,hw,hzc,hwc,hzw⟩ := blended_pairs p r
  let W := fun s => ∑ i, coordMoment (w s i)
  have hW : Continuous W := by
    have hc := coordMoment_contDiff.continuous
    unfold W
    fun_prop
  let y := fun s => phaseRay p.2.2.2.2 (d - W s)
  have hy : Continuous y := (phaseRay_continuous _).comp (continuous_const.sub hW)
  have hy0 : y 0 = p.2.2.2.2 := by
    unfold y W
    rw [hw,← hd,add_sub_cancel_left,phaseRay_initial]
  let f := fun s => (p.1,z s,w s,p.2.2.2.1,y s)
  refine ⟨f,by unfold f; fun_prop,by simp [f,hz,hw,hy0],?_⟩
  filter_upwards [leaves_walls (balance p) r hreg.2,Ioc_mem_nhdsGT zero_lt_one] with s hn hs
  obtain ⟨hpr,hb,hle⟩ := hzw s ⟨hs.1.le,hs.2⟩
  have hpos : W s < d := by
    have h₁ := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (coordMoment_nonneg _)).trans hd.le) (sub_nonneg.mpr hs.2)
    have h₂ := mul_lt_mul_of_pos_left hreg.1 hs.1
    exact hle.trans_lt ((add_lt_add_of_le_of_lt h₁ h₂).trans_eq (by ring))
  have hym : coordMoment (y s) = d - W s := phaseRay_moment _ (sub_nonneg.mpr hpos.le)
  have hfam : f s ∈ family L := by
    refine ⟨((1-s : ℝ) : ℂ) • v,?_,?_⟩
    · rw [map_smul,← hprod]
      exact hpr
    · simp [f,ht,hU]
  have ham : amount (f s) = d := by
    change W s + coordMoment (y s) + ∑ j, coordMoment (p.2.2.2.1 j) = d
    simp [hym,hU]
  have hbal : balance (f s) = (1-s) • balance p + s • r := hb
  have hmem : balance (f s) ∈ A := hbal.symm ▸
    hA hp.2 hr (sub_nonneg.mpr hs.2) hs.1.le (sub_add_cancel _ _)
  have hsl : realSlack (balance (f s)) < d :=
    (realSlack_le_sum (a := fun i => coordMoment (z s i)) (b := fun i => coordMoment (w s i))
      (fun _ => coordMoment_nonneg _) (fun _ => coordMoment_nonneg _)).trans_lt hpos
  refine ⟨⟨⟨⟨hfam,rfl,ham⟩,hp.1.2⟩,hmem⟩,⟨hsl,hbal.symm ▸ hn⟩,hbal,?_⟩
  change 0 < coordMoment (y s)
  rw [hym]
  exact sub_pos.mpr hpos

/-- A single regular target balance suffices for density in the entire
source, including points at which several pairs vanish simultaneously. -/
theorem regular_cut_dense (L : Axis κ →L[ℂ] (ι → ℂ)) (hA : Convex ℝ A)
    (hreg : ∃ ℓ ∈ A, RegularLevel ℓ d) :
    Dense {x : cutLocus L A d 1 | RegularLevel (balance x.val) d} := by
  intro x
  obtain ⟨r,hr,h⟩ := hreg
  obtain ⟨f,hf,h₀,hm⟩ := regular_source_arc hA hr h x.property
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hd : ContinuousAt (fun s => dist x.val (f s)) 0 := by fun_prop
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), dist x.val (f s) < ε :=
    hd.eventually (gt_mem_nhds (show dist x.val (f 0) < ε by rwa [h₀,dist_self]))
  obtain ⟨s,⟨hs,hs',_⟩,hε'⟩ := (hm.and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨⟨f s,hs⟩,hs',hε'⟩

end Cutting.Degeneration.Transport


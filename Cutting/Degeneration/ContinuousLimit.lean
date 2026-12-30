module

public import Cutting.Degeneration.RemainingLength
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Extending a family of trajectories to remaining time zero

All trajectories obey the same bound, so we can replace every time
below s by s. The resulting continuous maps converge uniformly on
the entire closed cylinder, including its bottom face.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

open Set

variable {X E : Type*} [MetricSpace E] [Nonempty E]
variable {F : ℝ → X → E} {R : GradientRate} {δ : ℝ}

/-- Only the increments of the primitive near zero are needed. -/
def TailControl (F : ℝ → X → E) (R : GradientRate) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ x s t, 0 < s → s ≤ t → t ≤ δ →
    dist (F s x) (F t x) ≤ R.radius t - R.radius s

def endpoint (F : ℝ → X → E) (x : X) := limUnder (𝓝[>] (0 : ℝ)) (fun s => F s x)

def extendFlow (F : ℝ → X → E) (z : ℝ × X) : E :=
  if z.1 = 0 then endpoint F z.2 else F z.1 z.2

@[simp] theorem extendFlow_zero (F : ℝ → X → E) (x : X) :
    extendFlow F (0,x) = endpoint F x := by simp [extendFlow]

theorem extendFlow_pos (F : ℝ → X → E) {t : ℝ} (ht : 0 < t) (x : X) :
    extendFlow F (t,x) = F t x := by simp [extendFlow,ht.ne']

namespace TailControl

variable (h : TailControl F R δ)
include h

omit [Nonempty E] in
theorem cauchy (x : X) : Cauchy (map (fun s => F s x) (𝓝[>] 0)) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  let A := {s : ℝ | 0 < s ∧ s ≤ δ ∧ R.radius s < ε}
  have ha : A ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h.1),
      R.tendsto_zero.eventually (gt_mem_nhds hε)] with s hs hd hr
    exact ⟨hs,hd,hr⟩
  refine ⟨(fun s => F s x) '' A, image_mem_map ha, ?_⟩
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  rcases le_total s t with hst | hts
  · exact lt_of_le_of_lt (h.2 x s t hs.1 hst ht.2.1)
      ((sub_le_self _ (R.radius_nonneg hs.1.le)).trans_lt ht.2.2)
  · rw [dist_comm]
    exact lt_of_le_of_lt (h.2 x t s ht.1 hts hs.2.1)
      ((sub_le_self _ (R.radius_nonneg ht.1.le)).trans_lt hs.2.2)

variable [CompleteSpace E]

theorem tendsto (x : X) : Tendsto (fun s => F s x) (𝓝[>] 0) (𝓝 (endpoint F x)) :=
  tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (h.cauchy x))

theorem dist_endpoint (x : X) {t : ℝ} (ht : 0 < t) (hd : t ≤ δ) :
    dist (endpoint F x) (F t x) ≤ R.radius t := by
  refine le_of_tendsto ((h.tendsto x).dist tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht)] with s hs hst
  exact (h.2 x s t hs hst hd).trans (sub_le_self _ (R.radius_nonneg (le_of_lt hs)))

theorem uniform : TendstoUniformly F (endpoint F) (𝓝[>] 0) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h.1),
    R.tendsto_zero.eventually (gt_mem_nhds hε)] with t ht hd hr
  exact fun x => (h.dist_endpoint x ht hd).trans_lt hr

theorem dist_extendFlow (x : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ δ) :
    dist (extendFlow F (s,x)) (extendFlow F (t,x)) ≤ R.radius t - R.radius s := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  rw [extendFlow_pos F (hs.trans_lt hst)]
  rcases hs.eq_or_lt with rfl | hs
  · rw [extendFlow_zero, R.radius_zero, sub_zero]
    exact h.dist_endpoint x hst ht
  · rw [extendFlow_pos F hs]
    exact h.2 x s t hs hst.le ht

theorem uniform_truncation :
    TendstoUniformlyOn (fun s (z : ℝ × X) => F (max s z.1) z.2)
      (extendFlow F) (𝓝[>] 0) (Icc 0 1 ×ˢ (univ : Set X)) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h.1),
    R.tendsto_zero.eventually (gt_mem_nhds hε)] with s hs hd hr
  have hs' : 0 < s := hs
  rintro ⟨t,x⟩ htx
  have ht : 0 ≤ t := htx.1.1
  change dist (extendFlow F (t,x)) (F (max s t) x) < ε
  rcases le_total s t with hst | hts
  · rw [max_eq_right hst, extendFlow_pos F (hs'.trans_le hst), dist_self]
    exact hε
  · rw [max_eq_left hts, ← extendFlow_pos F hs']
    exact (h.dist_extendFlow x ht hts hd).trans_lt
      ((sub_le_self _ (R.radius_nonneg ht)).trans_lt hr)

variable [TopologicalSpace X]

theorem continuousOn (hc : ContinuousOn (fun z : ℝ × X => F z.1 z.2) (Ioc 0 1 ×ˢ univ)) :
    ContinuousOn (extendFlow F) (Icc 0 1 ×ˢ univ) := by
  apply h.uniform_truncation.continuousOn
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with s hs hs'
  have hc' : Continuous (fun z : ℝ × X => (max s z.1, z.2)) :=
    (continuous_const.max continuous_fst).prodMk continuous_snd
  exact hc.comp hc'.continuousOn fun z hz =>
    ⟨⟨lt_of_lt_of_le hs (le_max_left _ _), max_le hs' hz.1.2⟩, mem_univ _⟩

theorem continuous_endpoint (hc : ContinuousOn (fun z : ℝ × X => F z.1 z.2) (Ioc 0 1 ×ˢ univ)) :
    Continuous (endpoint F) := by
  have he := (h.continuousOn hc).comp_continuous
    (show Continuous (fun x : X => ((0 : ℝ),x)) from continuous_const.prodMk continuous_id)
    (fun _ => ⟨⟨le_rfl,zero_le_one⟩,mem_univ _⟩)
  simpa only [Function.comp_def, extendFlow_zero] using he

end TailControl

end Cutting.Degeneration.Transport

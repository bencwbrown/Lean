module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Joint continuity on a compact strip

On any compact subset of the open locus of a smooth vector field,
one Lipschitz constant works for all trajectories that stay there.
Grönwall controls the effect of varying the start. Varying time on
the reference trajectory then proves joint continuity.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace Cutting.Degeneration.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → E} {K U : Set E} {T : ℝ}

theorem wall_lipschitz (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hk : IsCompact K) (hs : K ⊆ U) : ∃ C, LipschitzOnWith C f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  intro x hx
  have hd : ContDiffAt ℝ 1 f x := (hf x (hs hx)).of_le (by simp)
  obtain ⟨C,V,hV,hC⟩ := hd.exists_lipschitzOnWith
  exact ⟨C,V,mem_nhdsWithin_of_mem_nhds hV,hC⟩

private theorem gronwall_strip {C : NNReal} (hC : LipschitzOnWith C f K)
    {p q : ℝ → E} (hp : MapsTo p (Icc 0 T) K) (hq : MapsTo q (Icc 0 T) K)
    (hdp : ∀ t ∈ Icc 0 T, HasDerivAt p (f (p t)) t)
    (hdq : ∀ t ∈ Icc 0 T, HasDerivAt q (f (q t)) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    dist (p t) (q t) ≤ dist (p 0) (q 0) * Real.exp (C * (t - 0)) :=
  dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := fun _ => K)
    (K := C) (fun _ _ => hC)
    (fun u hu => (hdp u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hdp u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (fun _ hu => hp (Ico_subset_Icc_self hu))
    (fun u hu => (hdq u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hdq u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (fun _ hu => hq (Ico_subset_Icc_self hu)) le_rfl t ht

theorem wall_unique (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hk : IsCompact K) (hs : K ⊆ U) (_hT : 0 ≤ T)
    {p q : ℝ → E} (hp : MapsTo p (Icc 0 T) K) (hq : MapsTo q (Icc 0 T) K)
    (hdp : ∀ t ∈ Icc 0 T, HasDerivAt p (f (p t)) t)
    (hdq : ∀ t ∈ Icc 0 T, HasDerivAt q (f (q t)) t)
    (he : p 0 = q 0) : EqOn p q (Icc 0 T) := by
  obtain ⟨C,hC⟩ := wall_lipschitz hf hk hs
  intro t ht
  simpa only [he, dist_self, zero_mul, dist_le_zero] using gronwall_strip hC hp hq hdp hdq t ht

theorem wall_continuous (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hk : IsCompact K) (hs : K ⊆ U) (_hT : 0 ≤ T)
    {X : Type*} [TopologicalSpace X] {P : ℝ → X → E}
    (h0 : Continuous (P 0))
    (hm : ∀ x t, t ∈ Icc (0 : ℝ) T → P t x ∈ K)
    (hd : ∀ x t, t ∈ Icc (0 : ℝ) T → HasDerivAt (fun s => P s x) (f (P t x)) t) :
    ContinuousOn (fun z : ℝ × X => P z.1 z.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨C,hC⟩ := wall_lipschitz hf hk hs
  rintro ⟨t,x⟩ hx
  let B : ℝ × X → ℝ := fun z =>
    dist (P 0 z.2) (P 0 x) * Real.exp (C * (z.1 - 0)) + dist (P z.1 x) (P t x)
  have ht : ContinuousAt (fun z : ℝ × X => P z.1 x) (t,x) :=
    (hd x t hx.1).continuousAt.comp (f := Prod.fst) (x := (t,x)) continuousAt_fst
  have hc : ContinuousAt B (t,x) :=
    (((h0.comp continuous_snd).continuousAt.dist continuousAt_const).mul
      (continuousAt_const.mul (continuousAt_fst.sub continuousAt_const)).rexp).add
      (ht.dist continuousAt_const)
  have hz : B (t,x) = 0 := by simp [B]
  refine Metric.continuousWithinAt_iff'.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hc.preimage_mem_nhds (gt_mem_nhds (show B (t,x) < ε by rwa [hz])))] with z hz' he
  refine lt_of_le_of_lt (le_trans (dist_triangle _ (P z.1 x) _) ?_) (show B z < ε from he)
  exact add_le_add_left (gronwall_strip hC
    (p := fun s => P s z.2) (q := fun s => P s x)
    (fun u hu => hm _ u hu) (fun u hu => hm _ u hu)
    (hd z.2) (hd x) z.1 hz'.1) _

end Cutting.Degeneration.Transport

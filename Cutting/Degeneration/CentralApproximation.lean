module

public import Cutting.Degeneration.CutOrbit
import Cutting.Degeneration.BalancedPair

/-!
# Approximating every central point at fixed balance

With U the transverse coordinate of the central point, perturb the
axis from (q,0) to (q,sU) and lift the products continuously at fixed
balance. Restore the cutting equation by replacing U with r(s)U. The
link then determines the time as s/(s+r(s)), which tends to zero.
When U is zero the products already stay fixed and r can be one.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Filter Set Topology

variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ}

private theorem replenish_amount (U : κ → ℂ) {a : ℝ → ℝ} (ha : Continuous a)
    (hd : a 0 + (∑ j, coordMoment (U j)) = d)
    (hU : U = 0 → ∀ s, a s = a 0) :
    ∃ r : ℝ → ℝ, r 0 = 1 ∧ Continuous r ∧ ∀ᶠ s in 𝓝 0,
      0 < r s ∧ a s + (∑ j, coordMoment (((r s : ℂ) • U) j)) = d := by
  by_cases hu : U = 0
  · refine ⟨fun _ => 1,rfl,continuous_const,Eventually.of_forall fun s => ⟨zero_lt_one,?_⟩⟩
    simpa only [hU hu s, Complex.ofReal_one, one_smul] using hd
  let B := ∑ j, coordMoment (U j)
  have hB : 0 < B := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun _ _ => coordMoment_nonneg _) ⟨j,Finset.mem_univ _,
      div_pos (Complex.normSq_pos.mpr hj) zero_lt_two⟩
  have hd0 : d - a 0 = B := sub_eq_iff_eq_add'.mpr hd.symm
  refine ⟨fun s => Real.sqrt ((d - a s) / B),?_,by fun_prop,?_⟩
  · simp [hd0,div_self hB.ne']
  have h0 : a 0 < d := sub_pos.mp (hd0.symm ▸ hB)
  filter_upwards [ha.continuousAt.eventually (gt_mem_nhds h0)] with s hs
  have hpos := div_pos (sub_pos.mpr hs) hB
  refine ⟨Real.sqrt_pos.mpr hpos,?_⟩
  have hmul (r : ℝ) : (∑ j, coordMoment (((r : ℂ) • U) j)) = r^2 * B := by
    rw [show B = ∑ j, coordMoment (U j) from rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, coordMoment, coordMoment, Complex.normSq_mul,
      Complex.normSq_ofReal, sq, mul_div_assoc]
  rw [hmul,Real.sq_sqrt hpos.le,div_mul_cancel₀ _ hB.ne',add_sub_cancel]

omit [Fintype κ] in
private theorem link_rescaled (U : κ → ℂ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (1 - ((s/(s+r) : ℝ) : ℂ)) • ((s : ℂ) • U) =
      ((s/(s+r) : ℝ) : ℂ) • ((r : ℂ) • U) := by
  rw [smul_smul,smul_smul]
  apply congrArg (fun z : ℂ => z • U)
  have he : (1 - s / (s+r)) * s = (s / (s+r)) * r := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add, ← mul_add, add_comm r s,
      div_mul_cancel₀ _ (add_pos hs hr).ne']
  exact_mod_cast he

omit [Fintype ι] [Fintype κ] in
/-- Vary the product of each pair without changing its balance. The
chosen sections pass through the prescribed point, even at double zeros. -/
private theorem perturb_from_axis {p : Ambient ι κ} (hp : p ∈ family L) (ht : p.1 = 0) :
    ∃ (q : ℂ) (z w : ℝ → ι → ℂ),
      z 0 = p.2.1 ∧ w 0 = p.2.2.1 ∧ Continuous z ∧ Continuous w ∧
      (∀ s, (fun i => z s i * w s i) = L (q,(s : ℂ) • p.2.2.2.1)) ∧
      (∀ s, (fun i => coordMoment (z s i) - coordMoment (w s i)) = balance p) ∧
      (p.2.2.2.1 = 0 → ∀ s, w s = w 0) := by
  obtain ⟨⟨q,v⟩,hprod,hlink⟩ := hp
  have hv : v = 0 := by simpa [ht] using hlink
  subst v
  choose f hf hc hm using fun i => perturb_pair_continuous (p.2.1 i) (p.2.2.1 i)
  let Q := fun s : ℝ => L (q,(s : ℂ) • p.2.2.2.1)
  have hQ : Continuous Q := by unfold Q; fun_prop
  have hzero (i : ι) : f i (Q 0 i) = (p.2.1 i,p.2.2.1 i) := by
    unfold Q
    rw [Complex.ofReal_zero,zero_smul,← hprod]
    exact hf i
  have hcont (i : ι) : Continuous (fun s => f i (Q s i)) :=
    (hc i).comp ((continuous_apply i).comp hQ)
  refine ⟨q,fun s i => (f i (Q s i)).1,fun s i => (f i (Q s i)).2,
    funext fun i => congrArg Prod.fst (hzero i),funext fun i => congrArg Prod.snd (hzero i),
    continuous_pi fun i => (hcont i).fst,continuous_pi fun i => (hcont i).snd,
    fun s => funext fun i => (hm i (Q s i)).1,fun s => funext fun i => (hm i (Q s i)).2,?_⟩
  intro hU s
  simp [Q,hU]

/-- Through every point of the central cut there is a continuous-at-zero
arc in the family approaching it from positive times, keeping both the
real balances and the auxiliary coordinate fixed. -/
theorem central_arc {p : Ambient ι κ} (hp : p ∈ cutLocus L A d 0) :
    ∃ (t : ℝ → ℝ) (c : ℝ → Ambient ι κ), t 0 = 0 ∧ c 0 = p ∧
      ContinuousAt t 0 ∧ ContinuousAt c 0 ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
        t s ∈ Ioc (0 : ℝ) 1 ∧ c s ∈ cutLocus L A d (t s) ∧ balance (c s) = balance p ∧
        (c s).2.2.2.2 = p.2.2.2.2 := by
  have hp0 : p.1 = 0 := by simpa using hp.1.2
  obtain ⟨q,z,w,hz,hw,hzc,hwc,hprod,hbal,hU⟩ := perturb_from_axis hp.1.1.1 hp0
  let a := fun s => (∑ i, coordMoment (w s i)) + coordMoment p.2.2.2.2
  have ha : Continuous a := by
    have hc := coordMoment_contDiff.continuous
    unfold a
    fun_prop
  have hd : a 0 + (∑ j, coordMoment (p.2.2.2.1 j)) = d := by
    unfold a
    rw [hw]
    exact hp.1.1.2.2
  obtain ⟨r,hr,hrc,he⟩ := replenish_amount p.2.2.2.1 ha hd
    (fun hu s => by unfold a; rw [hU hu s])
  let t := fun s => s / (s + r s)
  let c := fun s => ((t s : ℂ),z s,w s,(r s : ℂ) • p.2.2.2.1,p.2.2.2.2)
  have ht : ContinuousAt t 0 := by
    unfold t
    fun_prop (disch := simp [hr])
  refine ⟨t,c,by simp [t],?_,ht,by unfold c; fun_prop,?_⟩
  · simp [c,t,hz,hw,hr]
    rw [← hp0]
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with s hs hs'
  have hs0 : 0 < s := hs
  have hpos := add_pos hs0 hs'.1
  have hb : balance (c s) = balance p := hbal s
  refine ⟨⟨div_pos hs0 hpos, (div_le_one hpos).mpr (le_add_of_nonneg_right hs'.1.le)⟩,
    ⟨⟨⟨⟨(q,(s : ℂ) • p.2.2.2.1),hprod s,link_rescaled _ hs0 hs'.1⟩,rfl,hs'.2⟩,rfl⟩,
      hb.symm ▸ hp.2⟩,hb,rfl⟩

/-- This approximation works also at singular balances, including the
boundary of the slack region. -/
theorem central_approximation (y : cutLocus L A d 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Ioc (0 : ℝ) 1, t ≤ ε ∧ ∃ z : cutLocus L A d t, dist y.val z.val < ε := by
  obtain ⟨t,c,ht,hc,htc,hcc,h⟩ := central_arc y.property
  have htε : ∀ᶠ s in 𝓝 (0 : ℝ), t s < ε :=
    htc.eventually (gt_mem_nhds (show t 0 < ε by rwa [ht]))
  have hd : ContinuousAt (fun s => dist y.val (c s)) 0 := by fun_prop
  have hdε : ∀ᶠ s in 𝓝 (0 : ℝ), dist y.val (c s) < ε :=
    hd.eventually (gt_mem_nhds (show dist y.val (c 0) < ε by rwa [hc,dist_self]))
  obtain ⟨s,⟨hs,hp,_⟩,ht',hd'⟩ := (h.and ((htε.and hdε).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t s,hs,ht'.le,⟨c s,hp⟩,hd'⟩

end Cutting.Degeneration.Transport


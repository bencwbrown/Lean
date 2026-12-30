module

public import Cutting.Degeneration.TransportHomeomorph
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Agreement with the regular endpoint

At a fixed regular balance the sign chart gives a smooth extension
of the ambient vector field near the compact segment. Uniqueness on
each truncated interval identifies any proposed positive-time solution
with the old regular trajectory, hence determines its limiting value.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ}

theorem regular_segment_lipschitz (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    ∃ K, LipschitzOnWith K (familyField L) (segment L ℓ d) := by
  obtain ⟨R,hR⟩ := decoder_exists hL
  let g := fun p => chartTangent L ℓ (readChart R ℓ p)
    (gradientHamiltonian L ℓ (readChart R ℓ p))
  have he (p) (hp : p ∈ segment L ℓ d) : familyField L p = g p := by
    have hm := joint_subset_patch h hp.1
    have hb : readChart R ℓ p ∈ domain ι κ := hm.2
    exact (congrArg (familyField L) (write_read hR hm)).symm.trans (familyField_chart hL ℓ hb)
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (segment_compact hL ℓ d)
  intro p hp
  have hb : readChart R ℓ p ∈ domain ι κ := (joint_subset_patch h hp.1).2
  have hs : ContDiffAt ℝ ∞ g p :=
    ((chartTangent_smooth L ℓ hb).clm_apply (gradientHamiltonian_smooth hL ℓ hb)).comp p
      ((readChart_smooth R ℓ).restrict_scalars ℝ).contDiffAt
  have hs' : ContDiffAt ℝ 1 g p := hs.of_le (by simp)
  obtain ⟨K,U,hU,hLip⟩ := hs'.exists_lipschitzOnWith
  refine ⟨K,U ∩ segment L ℓ d, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin, ?_⟩
  intro x hx y hy
  rw [he x hx.2, he y hy.2]
  exact hLip hx.1 hy.1

/-- The variable of f is the remaining parameter. The regular trajectory
q is parametrised by elapsed time, so we compare q(u) with f(1-u). -/
theorem regular_agreement (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (a : levelAt L ℓ d 1) (f : ℝ → Ambient ι κ)
    (h1 : f 1 = a.val) (hmem : ∀ t ∈ Ioc (0 : ℝ) 1, f t ∈ levelAt L ℓ d t)
    (hder : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt f (-(familyField L (f t))) t) :
    Tendsto f (𝓝[>] 0) (𝓝 (regularEndpoint hL h a).val) := by
  obtain ⟨D,q,_,hc,h₀,h₁,hq0,hq1,hq⟩ :=
    (regularEndpoint_spec hL h a).trajectory hL a.property.1
  have hD : Icc (0 : ℝ) 1 ⊆ D := hc.ordConnected.out h₀ h₁
  obtain ⟨K,hK⟩ := regular_segment_lipschitz hL h
  let g := fun u : ℝ => f (1-u)
  have hv (u) (hu : u ∈ Ico (0 : ℝ) 1) : 1-u ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr hu.2, sub_le_self _ hu.1⟩
  have hd (u) (hu : u ∈ Ico (0 : ℝ) 1) : HasDerivAt g (familyField L (g u)) u := by
    simpa only [neg_neg] using (hder _ (hv u hu)).comp_const_sub 1 u
  have hi : g 0 = q 0 := by rw [hq0]; simpa only [g,sub_zero] using h1
  have hlim : Tendsto (fun t : ℝ => q (1-t)) (𝓝[>] 0) (𝓝 (regularEndpoint hL h a).val) := by
    have hl : Tendsto (fun t : ℝ => 1-t) (𝓝[>] 0) (𝓝 1) := by
      have h' : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id
      simpa only [sub_zero] using
        (h'.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    rw [← hq1]
    exact (hq 1 h₁).1.continuousAt.tendsto.comp hl
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by exact zero_lt_one)] with t ht
  have hs : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hsub : Icc (0 : ℝ) (1-t) ⊆ Ico (0 : ℝ) 1 :=
    fun _ hu => ⟨hu.1,hu.2.trans_lt (sub_lt_self _ ht.1)⟩
  have hq' := fun u (hu : u ∈ Icc (0 : ℝ) (1-t)) => hq u (hD (Ico_subset_Icc_self (hsub hu)))
  have he : EqOn g q (Icc (0 : ℝ) (1-t)) := by
    refine ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => familyField L) (s := fun _ => segment L ℓ d) (K := K) (fun _ _ => hK)
      (fun u hu => (hd u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (hsub (Ico_subset_Icc_self hu))).hasDerivWithinAt) ?_
      (fun u hu => (hq' u hu).1.continuousAt.continuousWithinAt)
      (fun u hu => (hq' u (Ico_subset_Icc_self hu)).1.hasDerivWithinAt) ?_ hi
    · intro u hu
      have hv' := hv u (hsub (Ico_subset_Icc_self hu))
      have hm := hmem _ hv'
      exact ⟨hm.1,1-u,Ioc_subset_Icc_self hv',hm.2.symm⟩
    · intro u hu
      obtain ⟨_,hm,hp,_⟩ := hq' u (Ico_subset_Icc_self hu)
      refine ⟨hm,1-u,Ioc_subset_Icc_self (hv _ (hsub (Ico_subset_Icc_self hu))),?_⟩
      rw [hp,a.property.2,Complex.ofReal_sub]
  simpa only [g,sub_sub_cancel] using (he (right_mem_Icc.mpr hs)).symm

end Cutting.Degeneration.Transport

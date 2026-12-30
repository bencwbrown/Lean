module

public import Cutting.Degeneration.IntervalContinuation
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.PathConnected

/-!
# Continuing a smooth field on a compact trapping set

The field may be singular outside the open set `U`. At any point of
the compact set `K ⊆ U`, Picard–Lindelöf gives a solution for all
nearby initial conditions on a common interval in `U`. A finite cover
makes the time uniform on `K`. We can therefore use
`intervalContinuation` as soon as conservation laws trap the relevant
part of each trajectory in `K`.
-/

@[expose] public noncomputable section

open Filter Topology Metric Set
open scoped ContDiff

namespace Cutting.Degeneration.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → E} {U : Set E}

/-- Two solutions passing through the same point of the open set agree
on a neighbourhood of the specified time. -/
private theorem wall_germ (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    {p q : ℝ → E} {t₀ : ℝ} (hb : p t₀ ∈ U)
    (hp : ∀ᶠ t in 𝓝 t₀, HasDerivAt p (f (p t)) t)
    (hq : ∀ᶠ t in 𝓝 t₀, HasDerivAt q (f (q t)) t)
    (he : p t₀ = q t₀) : p =ᶠ[𝓝 t₀] q := by
  have hd : ContDiffAt ℝ 1 f (p t₀) :=
    (hf _ hb).of_le (by simp)
  obtain ⟨K, U, hU, hLip⟩ := hd.exists_lipschitzOnWith
  have hpU : ∀ᶠ t in 𝓝 t₀, p t ∈ U := hp.self_of_nhds.continuousAt.preimage_mem_nhds hU
  have hqU : ∀ᶠ t in 𝓝 t₀, q t ∈ U :=
    hq.self_of_nhds.continuousAt.preimage_mem_nhds (he ▸ hU)
  exact ODE_solution_unique_of_eventually (v := fun _ => f)
    (s := fun _ => U) (K := K) (Eventually.of_forall fun _ => hLip)
    (hp.and hpU) (hq.and hqU) he

/-- If two trajectories meet once, they agree on their common open
time interval. Only one of the two curves needs an explicit open set
membership assumption, since we compare them at coincidence points. -/
private theorem wall_unique_open (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    {p q : ℝ → E} {s : Set ℝ} (ho : IsOpen s) (hs : IsPreconnected s)
    (hb : Set.MapsTo p s U)
    (hp : ∀ t ∈ s, HasDerivAt p (f (p t)) t)
    (hq : ∀ t ∈ s, HasDerivAt q (f (q t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (he : p t₀ = q t₀) : Set.EqOn p q s := by
  let S := {t | p t = q t}
  have hu {t : ℝ} (ht : t ∈ s) (heq : p t = q t) : t ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr (wall_germ hf (hb ht)
      (eventually_of_mem (ho.mem_nhds ht) hp) (eventually_of_mem (ho.mem_nhds ht) hq) heq)
  have hc : closure (interior S) ∩ s ⊆ interior S := by
    rintro t ⟨ht, ht'⟩
    apply hu ht'
    exact tendsto_nhds_unique_of_frequently_eq (hp t ht').continuousAt (hq t ht').continuousAt
      ((mem_closure_iff_frequently.mp ht).mono fun _ hx => interior_subset hx)
  have h := hs.subset_of_closure_inter_subset isOpen_interior ⟨t₀, ht₀, hu ht₀ he⟩ hc
  exact fun _ ht => interior_subset (h ht)

variable [CompleteSpace E]

/-- Simultaneous local existence and joint continuity in initial point
and time. We take the same positive radius for both variables. -/
private theorem wall_local (ho : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    {b : E} (hb : b ∈ U) :
    ∃ (δ : ℝ) (P : E × ℝ → E), 0 < δ ∧
      ContinuousOn P (ball b δ ×ˢ Ioo (-δ) δ) ∧
      MapsTo P (ball b δ ×ˢ Ioo (-δ) δ) U ∧
      ∀ x ∈ ball b δ, P (x, 0) = x ∧ ∀ t ∈ Ioo (-δ) δ,
        HasDerivAt (fun u => P (x, u)) (f (P (x, t))) t := by
  have hd : ContDiffAt ℝ 1 f b :=
    (hf _ hb).of_le (by simp)
  obtain ⟨ε, hε, a, r, M, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hd
  obtain ⟨P, hP, hc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_sub, zero_add] at hP hc
  have hr' : 0 < (r : ℝ) := hr
  have hB : closedBall b (r : ℝ) ×ˢ Ioo (-ε) ε ∈ 𝓝 (b, (0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds _ hr') (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
  have hC : ContinuousAt P (b, (0 : ℝ)) :=
    hc.continuousAt (mem_of_superset hB (prod_mono Subset.rfl Ioo_subset_Icc_self))
  have h₀ : P (b, 0) = b := (hP b (mem_closedBall_self hr'.le)).1
  have hm : P ⁻¹' U ∈ 𝓝 (b, (0 : ℝ)) :=
    hC.preimage_mem_nhds (ho.mem_nhds (h₀.symm ▸ hb))
  obtain ⟨δ, hδ, hS⟩ := Metric.mem_nhds_iff.mp (inter_mem hB hm)
  rw [← ball_prod_same, Real.ball_eq_Ioo, zero_sub, zero_add] at hS
  have h₁ := hS.trans inter_subset_left
  refine ⟨δ, P, hδ, hc.mono (h₁.trans (prod_mono Subset.rfl Ioo_subset_Icc_self)),
    fun _ hx => (hS hx).2, ?_⟩
  intro x hx
  have hxb : x ∈ closedBall b (r : ℝ) :=
    (h₁ (show (x, (0 : ℝ)) ∈ _ from ⟨hx, neg_lt_zero.mpr hδ, hδ⟩)).1
  refine ⟨(hP x hxb).1, fun t ht => ?_⟩
  have ht' : t ∈ Ioo (-ε) ε := (h₁ (show (x, t) ∈ _ from ⟨hx, ht⟩)).2
  exact ((hP x hxb).2 t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)

private theorem wall_common_time {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) {P : X → ℝ → Prop}
    (mono : ∀ x {δ ε}, δ ≤ ε → P x ε → P x δ)
    (h : ∀ x ∈ K, ∃ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, P y ε) :
    ∃ ε > (0 : ℝ), ∀ x ∈ K, P x ε := by
  refine hk.induction_on (p := fun S => ∃ ε > (0 : ℝ), ∀ x ∈ S, P x ε)
    ⟨1, zero_lt_one, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨ε, hε, hP⟩
    exact ⟨ε, hε, fun x hx => hP x (hst hx)⟩
  · rintro s t ⟨δ, hδ, hd⟩ ⟨ε, hε, he⟩
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    rintro x (hx | hx)
    · exact mono x (min_le_left _ _) (hd x hx)
    · exact mono x (min_le_right _ _) (he x hx)
  · intro x hx
    obtain ⟨ε, hε, hP⟩ := h x hx
    exact ⟨{y | P y ε}, mem_nhdsWithin_of_mem_nhds hP, ε, hε, fun _ hy => hy⟩

/-- The local existence time can be chosen uniformly on K. -/
private theorem wall_compact (ho : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    {K : Set E} (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ K, ∃ p : ℝ → E, p 0 = b ∧
      Set.MapsTo p (Set.Ioo (-ε) ε) U ∧
      ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt p (f (p t)) t := by
  refine wall_common_time hk ?_ ?_
  · rintro x δ ε hle ⟨p, hp, hm, hd⟩
    have hsub : Ioo (-δ) δ ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hle) hle
    exact ⟨p, hp, fun _ ht => hm (hsub ht), fun t ht => hd t (hsub ht)⟩
  · intro x hx
    obtain ⟨ε, P, hε, _, hm, hd⟩ := wall_local ho hf (hs hx)
    refine ⟨ε, hε, eventually_of_mem (ball_mem_nhds x hε) ?_⟩
    intro y hy
    exact ⟨fun t => P (y, t), (hd y hy).1, fun _ ht => hm ⟨hy, ht⟩, (hd y hy).2⟩

/-- Continue to the endpoint and retain a two-sided solution around it.
The trapping hypothesis is needed only up to time `T`. -/
theorem wall_continue {K : Set E} {T : ℝ} {x : E} (ho : IsOpen U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (hk : IsCompact K) (hs : K ⊆ U)
    (hT : 0 ≤ T) (hx : x ∈ K)
    (keep : ∀ (p : ℝ → E) (D : Set ℝ), Convex ℝ D → 0 ∈ D → p 0 = x →
      MapsTo p D U → (∀ t ∈ D, HasDerivAt p (f (p t)) t) → ∀ t ∈ D ∩ Icc 0 T, p t ∈ K) :
    ∃ (D : Set ℝ) (p : ℝ → E), IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ T ∈ D ∧
      p 0 = x ∧ MapsTo p D U ∧ (∀ t ∈ D, HasDerivAt p (f (p t)) t) ∧
      MapsTo p (Icc 0 T) K := by
  obtain ⟨ε, hε, hl⟩ := wall_compact ho hf hk hs
  obtain ⟨D, p, hD, hC, h₀, h₁, hp, hm, hd⟩ := intervalContinuation (f := f) (I := Icc 0 T)
    hε (convex_Icc _ _) (left_mem_Icc.mpr hT) hx hl (wall_unique_open hf)
    keep (right_mem_Icc.mpr hT)
  have hsub : Icc 0 T ⊆ D := hC.ordConnected.out h₀ h₁
  exact ⟨D, p, hD, hC, h₀, h₁, hp, hm, hd,
    fun t ht => keep p D hC h₀ hp hm hd t ⟨hsub ht, ht⟩⟩

end Cutting.Degeneration.Transport

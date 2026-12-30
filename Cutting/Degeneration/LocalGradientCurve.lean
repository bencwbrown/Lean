module

public import Cutting.Degeneration.GradientHamiltonian
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Integral curves in a sign chart

The chart is open in all parameter directions, so Picard–Lindelöf
supplies a two-sided interval even when the initial parameter is zero.
We shrink that interval inside the sign chart and use the local
Lipschitz estimate there to prove uniqueness.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)}

/-- A solution stays in the open sign chart for small times of either sign. -/
theorem localGradientCurve (hL : Function.Injective L) (ℓ : ι → ℝ) {b : Model ι κ}
    (hb : b ∈ domain ι κ) :
    ∃ (ε : ℝ) (p : ℝ → Model ι κ), 0 < ε ∧ p 0 = b ∧
      Set.MapsTo p (Set.Ioo (-ε) ε) (domain ι κ) ∧
      ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt p (gradientHamiltonian L ℓ (p t)) t := by
  have hd : ContDiffAt ℝ 1 (gradientHamiltonian L ℓ) b :=
    (gradientHamiltonian_smooth hL ℓ hb).of_le (by simp)
  obtain ⟨p, hp, r, hr, h⟩ :=
    hd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  rw [zero_sub, zero_add] at h
  have h₀ : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have ha : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ domain ι κ :=
    (h 0 h₀).continuousAt.preimage_mem_nhds
      ((domain_open ι κ).mem_nhds (by rw [hp]; exact hb))
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff_ball.mp
    (ha.and (eventually_mem_set.mpr (Ioo_mem_nhds h₀.1 h₀.2)))
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at he
  exact ⟨ε, p, hε, hp, fun _ ht => (he _ ht).1, fun t ht => h t (he _ ht).2⟩

/-- Two solutions passing through the same point of the chart agree
on a neighbourhood of the specified time. -/
theorem gradientCurve_unique_germ (hL : Function.Injective L) (ℓ : ι → ℝ)
    {p q : ℝ → Model ι κ} {t₀ : ℝ} (hb : p t₀ ∈ domain ι κ)
    (hp : ∀ᶠ t in 𝓝 t₀, HasDerivAt p (gradientHamiltonian L ℓ (p t)) t)
    (hq : ∀ᶠ t in 𝓝 t₀, HasDerivAt q (gradientHamiltonian L ℓ (q t)) t)
    (he : p t₀ = q t₀) : p =ᶠ[𝓝 t₀] q := by
  have hd : ContDiffAt ℝ 1 (gradientHamiltonian L ℓ) (p t₀) :=
    (gradientHamiltonian_smooth hL ℓ hb).of_le (by simp)
  obtain ⟨K, U, hU, hLip⟩ := hd.exists_lipschitzOnWith
  have hpU : ∀ᶠ t in 𝓝 t₀, p t ∈ U := hp.self_of_nhds.continuousAt.preimage_mem_nhds hU
  have hqU : ∀ᶠ t in 𝓝 t₀, q t ∈ U :=
    hq.self_of_nhds.continuousAt.preimage_mem_nhds (he ▸ hU)
  exact ODE_solution_unique_of_eventually (v := fun _ => gradientHamiltonian L ℓ)
    (s := fun _ => U) (K := K) (Eventually.of_forall fun _ => hLip)
    (hp.and hpU) (hq.and hqU) he

/-- If two trajectories meet once, they agree on their common open
time interval. Only one of the two curves needs an explicit chart
membership assumption, since we compare them at coincidence points. -/
theorem gradientCurve_unique (hL : Function.Injective L) (ℓ : ι → ℝ)
    {p q : ℝ → Model ι κ} {s : Set ℝ} (ho : IsOpen s) (hs : IsPreconnected s)
    (hb : Set.MapsTo p s (domain ι κ))
    (hp : ∀ t ∈ s, HasDerivAt p (gradientHamiltonian L ℓ (p t)) t)
    (hq : ∀ t ∈ s, HasDerivAt q (gradientHamiltonian L ℓ (q t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (he : p t₀ = q t₀) : Set.EqOn p q s := by
  let S := {t | p t = q t}
  have hu {t : ℝ} (ht : t ∈ s) (heq : p t = q t) : t ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr (gradientCurve_unique_germ hL ℓ (hb ht)
      (eventually_of_mem (ho.mem_nhds ht) hp) (eventually_of_mem (ho.mem_nhds ht) hq) heq)
  have hc : closure (interior S) ∩ s ⊆ interior S := by
    rintro t ⟨ht, ht'⟩
    apply hu ht'
    exact tendsto_nhds_unique_of_frequently_eq (hp t ht').continuousAt (hq t ht').continuousAt
      ((mem_closure_iff_frequently.mp ht).mono fun _ hx => interior_subset hx)
  have h := hs.subset_of_closure_inter_subset isOpen_interior ⟨t₀, ht₀, hu ht₀ he⟩ hc
  exact fun _ ht => interior_subset (h ht)

end Cutting.Degeneration.Transport

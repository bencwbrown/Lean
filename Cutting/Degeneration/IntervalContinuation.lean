module

public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.PathConnected

/-!
# Continuation from a uniform local existence time

The times reached by a trajectory on an open interval form an open set.
A uniform local existence time on the trapping set makes this set
relatively closed along the prescribed time interval. This permits
continuation in both time directions, including at the endpoints.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → E} {S K : Set E} {I : Set ℝ} {ε : ℝ} {x₀ : E}

private theorem ode_agree {D : Set ℝ} {p q : ℝ → E}
    (ho : IsOpen D) (he : EqOn q p D) (hp : ∀ t ∈ D, HasDerivAt p (f (p t)) t)
    {t : ℝ} (ht : t ∈ D) : HasDerivAt q (f (q t)) t := by
  rw [he ht]
  exact (hp t ht).congr_of_eventuallyEq (eventually_of_mem (ho.mem_nhds ht) fun _ h => he h)

/-- Every prescribed time in I can be reached on an open interval,
provided solutions stay in K during I and have a common local lifetime
there. Only the portions of the curves over I have to remain in K. -/
theorem intervalContinuation (hε : 0 < ε) (hI : Convex ℝ I) (hI₀ : 0 ∈ I) (hx : x₀ ∈ K)
    (loc : ∀ x ∈ K, ∃ p : ℝ → E, p 0 = x ∧ MapsTo p (Ioo (-ε) ε) S ∧
      ∀ t ∈ Ioo (-ε) ε, HasDerivAt p (f (p t)) t)
    (uniq : ∀ {p q : ℝ → E} {s : Set ℝ}, IsOpen s → IsPreconnected s → MapsTo p s S →
      (∀ t ∈ s, HasDerivAt p (f (p t)) t) → (∀ t ∈ s, HasDerivAt q (f (q t)) t) →
      ∀ {t₀ : ℝ}, t₀ ∈ s → p t₀ = q t₀ → EqOn p q s)
    (keep : ∀ (p : ℝ → E) (D : Set ℝ), Convex ℝ D → 0 ∈ D → p 0 = x₀ →
      MapsTo p D S → (∀ t ∈ D, HasDerivAt p (f (p t)) t) → ∀ t ∈ D ∩ I, p t ∈ K)
    {T : ℝ} (hT : T ∈ I) :
    ∃ (D : Set ℝ) (p : ℝ → E), IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ T ∈ D ∧
      p 0 = x₀ ∧ MapsTo p D S ∧ ∀ t ∈ D, HasDerivAt p (f (p t)) t := by
  classical
  let U := {t : ℝ | ∃ (D : Set ℝ) (p : ℝ → E), IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ t ∈ D ∧
    p 0 = x₀ ∧ MapsTo p D S ∧ ∀ s ∈ D, HasDerivAt p (f (p s)) s}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨D, p, hD, hc, hz, ht, hp⟩
    exact mem_of_superset (hD.mem_nhds ht) fun s hs => ⟨D, p, hD, hc, hz, hs, hp⟩
  have hz : (0 : ℝ) ∈ U := by
    obtain ⟨p, hp⟩ := loc x₀ hx
    have h : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    exact ⟨_, p, isOpen_Ioo, convex_Ioo _ _, h, h, hp⟩
  have hc : closure (I ∩ U) ⊆ U := by
    intro t ht
    obtain ⟨r, ⟨hr, D, p, hD, hDc, hDz, hDr, hp, hm, hd⟩, htr⟩ :=
      Metric.mem_closure_iff.mp ht ε hε
    obtain ⟨q, hq, hqm, hqd⟩ := loc (p r) (keep p D hDc hDz hp hm hd r ⟨hDr, hr⟩)
    let J := Metric.ball r ε
    let w := fun s => q (s - r)
    have hJ : IsOpen J := Metric.isOpen_ball
    have hJc : Convex ℝ J := convex_ball _ _
    have hJr : r ∈ J := Metric.mem_ball_self hε
    have hj {s : ℝ} (hs : s ∈ J) : s - r ∈ Ioo (-ε) ε :=
      abs_lt.mp (by rw [← Real.dist_eq]; exact hs)
    have hw : ∀ s ∈ J, HasDerivAt w (f (w s)) s :=
      fun s hs => (hqd _ (hj hs)).comp_sub_const s r
    have he : EqOn p w (D ∩ J) :=
      uniq (hD.inter hJ) (hDc.inter hJc).isPreconnected (fun _ h => hm h.1)
        (fun s h => hd s h.1) (fun s h => hw s h.2) ⟨hDr, hJr⟩ (by simp [w, hq])
    let u := D.piecewise p w
    have h₁ : EqOn u p D := piecewise_eqOn D p w
    have h₂ : EqOn u w J := by
      intro s hs
      by_cases hs' : s ∈ D
      · exact (h₁ hs').trans (he ⟨hs', hs⟩)
      · exact piecewise_eqOn_compl D p w hs'
    have hc' : Convex ℝ (D ∪ J) :=
      (hDc.isPreconnected.union r hDr hJr hJc.isPreconnected).convex
    refine ⟨D ∪ J, u, hD.union hJ, hc', .inl hDz, .inr htr, (h₁ hDz).trans hp, ?_, ?_⟩
    · rintro s (hs | hs)
      · rw [h₁ hs]
        exact hm hs
      · rw [h₂ hs]
        exact hqm (hj hs)
    · rintro s (hs | hs)
      · exact ode_agree hD h₁ hd hs
      · exact ode_agree hJ h₂ hw hs
  change T ∈ U
  by_contra hn
  have hcov : I ⊆ U ∪ (closure (I ∩ U))ᶜ := fun _ _ => or_iff_not_imp_left.mpr fun h y => h (hc y)
  obtain ⟨t, ht, hu, hv⟩ := hI.isPreconnected U _ ho isClosed_closure.isOpen_compl
    hcov ⟨0, hI₀, hz⟩ ⟨T, hT, fun h => hn (hc h)⟩
  exact hv (subset_closure ⟨ht, hu⟩)

end Cutting.Degeneration.Transport

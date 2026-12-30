module

public import Cutting.Degeneration.GradientRate
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A uniform gradient inequality near the central fibre

Only the points over zero need a local gradient inequality. At any
other point, continuity of the parameter lets us shorten the interval
so that the desired bound is vacuous nearby. Compact induction then
keeps the smaller coefficient, larger exponent and shorter interval at
each union. No continuity of the gradient size at zero is required.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

private def fallbackRate : GradientRate :=
  ⟨1, 1 / 2, zero_lt_one, half_pos zero_lt_one, half_lt_self zero_lt_one⟩

/-- On the unit interval the larger exponent gives the weaker lower bound. -/
private theorem commonLower (R S : GradientRate) :
    ∃ T : GradientRate, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      T.lower s ≤ R.lower s ∧ T.lower s ≤ S.lower s := by
  refine ⟨⟨min R.a S.a, max R.γ S.γ, lt_min R.ha S.ha,
    R.hγ.trans_le (le_max_left _ _), max_lt R.hγ1 S.hγ1⟩, ?_⟩
  rintro s ⟨hs,hs'⟩
  exact ⟨mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_ge hs hs'
    (le_max_left _ _)) (Real.rpow_nonneg hs.le _) R.ha.le,
    mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow_of_exponent_ge hs hs'
    (le_max_right _ _)) (Real.rpow_nonneg hs.le _) S.ha.le⟩

/-- Local estimates along the central fibre yield a single rate and a
single positive cutoff for the entire compact family. -/
theorem uniformGradient_of_local {X : Type*} [TopologicalSpace X] {K : Set X} {t G : X → ℝ}
    (hK : IsCompact K) (ht : Continuous t)
    (hloc : ∀ x ∈ K, t x = 0 → ∃ R : GradientRate,
      ∀ᶠ y in 𝓝 x, y ∈ K → 0 < t y → R.lower (t y) ≤ G y) :
    ∃ (R : GradientRate) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ y ∈ K, t y ∈ Set.Ioc 0 δ → R.lower (t y) ≤ G y := by
  apply hK.induction_on (p := fun A => ∃ (R : GradientRate) (δ : ℝ),
    0 < δ ∧ δ ≤ 1 ∧ ∀ y ∈ A, t y ∈ Set.Ioc 0 δ → R.lower (t y) ≤ G y)
  · exact ⟨fallbackRate,1,zero_lt_one,le_rfl,fun y hy => (Set.notMem_empty y hy).elim⟩
  · rintro A B hAB ⟨R,δ,hδ,hδ',h⟩
    exact ⟨R,δ,hδ,hδ',fun y hy => h y (hAB hy)⟩
  · rintro A B ⟨R,δ,hδ,hδ',hR⟩ ⟨S,ε,hε,_,hS⟩
    obtain ⟨T,hT⟩ := commonLower R S
    refine ⟨T,min δ ε,lt_min hδ hε,(min_le_left _ _).trans hδ',?_⟩
    rintro y hy ⟨hpos,hsmall⟩
    have h₁ := hsmall.trans (min_le_left _ _)
    have h₂ := hsmall.trans (min_le_right _ _)
    obtain ⟨hr,hs⟩ := hT (t y) ⟨hpos,h₁.trans hδ'⟩
    rcases hy with hy | hy
    · exact hr.trans (hR y hy ⟨hpos,h₁⟩)
    · exact hs.trans (hS y hy ⟨hpos,h₂⟩)
  · intro x hx
    rcases lt_trichotomy (t x) 0 with hneg | hzero | hpos
    · refine ⟨{y | t y < 0}, ?_, fallbackRate,1,zero_lt_one,le_rfl,?_⟩
      · exact ht.continuousWithinAt.tendsto.eventually (eventually_lt_nhds hneg)
      · exact fun _ hy h => (lt_asymm h.1 hy).elim
    · obtain ⟨R,hR⟩ := hloc x hx hzero
      refine ⟨{y | 0 < t y → R.lower (t y) ≤ G y}, ?_, R,1,zero_lt_one,le_rfl,?_⟩
      · filter_upwards [hR.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyK
        exact hy hyK
      · exact fun _ hy h => hy h.1
    · refine ⟨{y | t x / 2 < t y}, ?_, fallbackRate,min (t x / 2) 1,
        lt_min (half_pos hpos) zero_lt_one,min_le_right _ _,?_⟩
      · exact ht.continuousWithinAt.tendsto.eventually (eventually_gt_nhds (half_lt_self hpos))
      · exact fun _ hy h => (not_lt_of_ge (h.2.trans (min_le_left _ _)) hy).elim

end Cutting.Degeneration.Transport

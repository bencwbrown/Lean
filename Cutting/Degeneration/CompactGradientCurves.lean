module

public import Cutting.Degeneration.LocalGradientCurve

/-!
# Joint continuity and a common existence time

Picard–Lindelöf gives a continuous solution map near each initial point.
After shrinking in initial point and time, the entire image lies in the
sign chart. Compactness then yields a common time for all starting points
in a given compact subset.
-/

@[expose] public noncomputable section

open Filter Topology Metric Set
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)}

/-- Simultaneous local existence and joint continuity in initial point
and time. We take the same positive radius for both variables. -/
theorem localContinuousGradientCurves (hL : Function.Injective L) (ℓ : ι → ℝ)
    {b : Model ι κ} (hb : b ∈ domain ι κ) :
    ∃ (δ : ℝ) (P : Model ι κ × ℝ → Model ι κ), 0 < δ ∧
      ContinuousOn P (ball b δ ×ˢ Ioo (-δ) δ) ∧
      MapsTo P (ball b δ ×ˢ Ioo (-δ) δ) (domain ι κ) ∧
      ∀ x ∈ ball b δ, P (x, 0) = x ∧ ∀ t ∈ Ioo (-δ) δ,
        HasDerivAt (fun u => P (x, u)) (gradientHamiltonian L ℓ (P (x, t))) t := by
  have hd : ContDiffAt ℝ 1 (gradientHamiltonian L ℓ) b :=
    (gradientHamiltonian_smooth hL ℓ hb).of_le (by simp)
  obtain ⟨ε, hε, a, r, M, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hd
  obtain ⟨P, hP, hc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_sub, zero_add] at hP hc
  have hr' : 0 < (r : ℝ) := hr
  have hB : closedBall b (r : ℝ) ×ˢ Ioo (-ε) ε ∈ 𝓝 (b, (0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds _ hr') (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
  have hC : ContinuousAt P (b, (0 : ℝ)) :=
    hc.continuousAt (mem_of_superset hB (prod_mono Subset.rfl Ioo_subset_Icc_self))
  have h₀ : P (b, 0) = b := (hP b (mem_closedBall_self hr'.le)).1
  have hm : P ⁻¹' domain ι κ ∈ 𝓝 (b, (0 : ℝ)) :=
    hC.preimage_mem_nhds ((domain_open ι κ).mem_nhds (h₀.symm ▸ hb))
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

private theorem common_time {X : Type*} [TopologicalSpace X] {K : Set X}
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

/-- The time bound is uniform on any compact subset of the chart,
independently of the parameter and of the pattern of vanishing products. -/
theorem compactGradientCurves (hL : Function.Injective L) (ℓ : ι → ℝ)
    {K : Set (Model ι κ)} (hk : IsCompact K) (hs : K ⊆ domain ι κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ K, ∃ p : ℝ → Model ι κ, p 0 = b ∧
      Set.MapsTo p (Set.Ioo (-ε) ε) (domain ι κ) ∧
      ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt p (gradientHamiltonian L ℓ (p t)) t := by
  refine common_time hk ?_ ?_
  · rintro x δ ε hle ⟨p, hp, hm, hd⟩
    have hsub : Ioo (-δ) δ ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hle) hle
    exact ⟨p, hp, fun _ ht => hm (hsub ht), fun t ht => hd t (hsub ht)⟩
  · intro x hx
    obtain ⟨ε, P, hε, _, hm, hd⟩ := localContinuousGradientCurves hL ℓ (hs hx)
    refine ⟨ε, hε, eventually_of_mem (ball_mem_nhds x hε) ?_⟩
    intro y hy
    exact ⟨fun t => P (y, t), (hd y hy).1, fun _ ht => hm ⟨hy, ht⟩, (hd y hy).2⟩

end Cutting.Degeneration.Transport

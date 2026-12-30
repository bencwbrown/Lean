module

public import Cutting.Degeneration.CutAtlas
public import Cutting.Degeneration.OrbitAtlasMaps

/-!
# Local smooth sections through prescribed representatives

The same normalisation gives a single smooth section on an open
neighbourhood of an orbit. We check its manifold smoothness by
rotating an arbitrary lift of the inverse chart into the domain of
the normalisation.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff
namespace Cutting.Degeneration.Transport

variable {E Q F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Q] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set E} {Z : Set Q} {π : S → Q}

def OrbitAtlas.HasSections (J : OrbitAtlas π Z F) : Prop :=
  letI := J.charts
  ∀ x : Z, ∀ a, π a = x.val → ∃ (O : Set Z) (s : Z → S), IsOpen O ∧ x ∈ O ∧ s x = a ∧
    (∀ y ∈ O, π (s y) = y.val) ∧ ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ (Subtype.val ∘ s) O

set_option maxHeartbeats 950000

theorem OrbitAtlas.sections (J : OrbitAtlas π Z F) (ho : IsOpenMap π)
    (move : ∀ p q : S, π p = π q → ∃ (g : S → S) (R : E →L[ℝ] E),
      g p = q ∧ (∀ b, (g b).val = R b.val) ∧ ∀ b, π (g b) = π b)
    (hr : ∀ a, π a ∈ Z → ∃ (r : E → E) (O : Set E), OrbitRetraction π a r O) :
    J.HasSections := by
  classical
  let _ := J.charts
  intro x a hx
  obtain ⟨r,D,h⟩ := hr a (by rw [hx]; exact x.property)
  let V := (Subtype.val : S → E) ⁻¹' D
  let O := (Subtype.val : Z → Q) ⁻¹' (π '' V)
  have hopen : IsOpen O := (ho V (h.openSet.preimage continuous_subtypeVal)).preimage
    continuous_subtypeVal
  have hO : x ∈ O := ⟨a,h.base,hx⟩
  have pick (y : Z) : ∃ p : S, p.val ∈ D ∧ (y ∈ O → π p = y.val) := by
    by_cases hy : y ∈ O
    · obtain ⟨p,hp,he⟩ := hy
      exact ⟨p,hp,fun _ => he⟩
    exact ⟨a,h.base,fun h' => (hy h').elim⟩
  choose p hp he using pick
  let s (y : Z) : S := ⟨r (p y).val,h.lands (hp y)⟩
  have read (y : Z) (q : S) (hq : q.val ∈ D) (heq : π q = y.val) :
      (s y).val = r q.val :=
    h.unique _ _ (hp y) hq ((he y ⟨q,hq,heq⟩).trans heq.symm)
  refine ⟨O,s,hopen,hO,Subtype.ext ((read x a h.base hx).trans h.fixed),
    fun y hy => (h.orbit (p y) (hp y)).trans (he y hy),?_⟩
  intro y hy
  let b := extChartAt 𝓘(ℝ,F) y
  have hb : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ b.symm (b y) := by
    have hh := contMDiffWithinAt_extChartAt_symm_range_self (I := 𝓘(ℝ,F)) (n := ∞) y
    exact hh.contMDiffAt (by simp)
  obtain ⟨q,hq,hq'⟩ := (J.smooth_iff _ _).mp hb
  have hi : b.symm (b y) = y := extChartAt_to_inv y
  have hv : π (q (b y)) = π (p y) := by rw [hq'.self_of_nhds,hi,he y hy]
  obtain ⟨γ,R,hγ,hR,hπ⟩ := move _ _ hv
  have hm : ContDiffAt ℝ ∞ (fun z => (γ (q z)).val) (b y) := by
    simp only [hR]
    exact R.contDiff.contDiffAt.comp _ hq
  have hd : (γ (q (b y))).val ∈ D := by rw [hγ]; exact hp y
  have hs : ContDiffAt ℝ ∞ ((Subtype.val ∘ s) ∘ b.symm) (b y) := by
    apply ((h.smooth.contDiffAt (h.openSet.mem_nhds hd)).comp (b y) hm).congr_of_eventuallyEq
    filter_upwards [hm.continuousAt.eventually (h.openSet.eventually_mem hd),hq'] with z hz hz'
    exact read _ _ hz ((hπ _).trans hz')
  apply ContMDiffAt.contMDiffWithinAt
  exact contMDiffAt_iff_source.mpr (contMDiffAt_iff_contDiffAt.mpr hs).contMDiffWithinAt

variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]
  {L : Axis κ →L[ℂ] (ι → ℂ)} {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {d t : ℝ}
  {W : σ → ι → ℤ}

set_option backward.isDefEq.respectTransparency.types false

theorem orbit_sections_of_comp {B : Type} [TopologicalSpace B]
    {f : S → B} (e : B ≃ₜ Q) (he : ∀ p, e (f p) = π p)
    (J : OrbitAtlas π Z F) (ho : IsOpenMap f)
    (move : ∀ p q : S, f p = f q → ∃ (g : S → S) (R : E →L[ℝ] E),
      g p = q ∧ (∀ b, (g b).val = R b.val) ∧ ∀ b, f (g b) = f b)
    (hr : ∀ a, π a ∈ Z → ∃ (r : E → E) (O : Set E), OrbitRetraction f a r O) :
    J.HasSections := by
  have eq (p q) : π p = π q ↔ f p = f q := by
    rw [← he p,← he q,e.injective.eq_iff]
  have hπ : IsOpenMap π := by
    rw [show π = e ∘ f from (funext he).symm]
    exact e.isOpenMap.comp ho
  refine J.sections hπ ?_ ?_
  · intro p q hp
    obtain ⟨g,R,hg,hR,hf⟩ := move p q ((eq _ _).mp hp)
    exact ⟨g,R,hg,hR,fun b => (eq _ _).mpr (hf b)⟩
  intro a ha
  obtain ⟨r,O,h⟩ := hr a ha
  exact ⟨r,O,h.openSet,h.base,h.fixed,h.smooth,h.lands,
    fun p hp => (eq _ _).mpr (h.orbit p hp),h.idempotent,
    fun p q hp hq h' => h.unique p q hp hq ((eq _ _).mp h')⟩

private theorem cut_retraction (B : σ → ι → ℤ)
    (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L) (a : cutLocus L (affineBalances U lam) d t) (hr : RegularLevel (balance a.val) d) :
    ∃ (r : Ambient ι κ → Ambient ι κ) (O : Set (Ambient ι κ)),
      OrbitRetraction (cutMk (phaseMap W).ker) a r O := by
  obtain ⟨s,hs,hd⟩ := level_retraction (U := U) (lam := lam) hL a hr
  obtain ⟨V,N,hV,hx,hN,hn,hor,hu⟩ := local_phase_normal W B hsplit a hr
  exact ⟨N ∘ s,OrbitRetraction.compose (π := cutMk (phaseMap W).ker) (a := a)
    hs hd hV hx hN hn hor hu⟩

theorem cut_sections (B : σ → ι → ℤ)
    (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L) {π : cutLocus L (affineBalances U lam) d t → Q}
    (e : CutOrbit L (affineBalances U lam) d t (phaseMap W).ker ≃ₜ Q)
    (he : ∀ p, e (cutMk (phaseMap W).ker p) = π p)
    (hr : ∀ p, π p ∈ Z → RegularLevel (balance p.val) d) (J : OrbitAtlas π Z F) :
    J.HasSections :=
  orbit_sections_of_comp (S := cutLocus L (affineBalances U lam) d t) (Z := Z) (π := π) (F := F)
    (f := cutMk (phaseMap W).ker) e he J (cutMk_isOpenMap _) (cut_move _)
    (fun a ha => cut_retraction B hsplit hL a (hr a ha))

end Cutting.Degeneration.Transport

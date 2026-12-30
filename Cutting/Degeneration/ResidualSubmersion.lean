module

public import Cutting.Degeneration.ResidualRegular
public import Cutting.Degeneration.ResidualPairing
public import Cutting.Degeneration.OrbitAtlasMaps
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The residual differential on quotient manifolds

A smooth local section through a representative projects to a smooth
section in any of the three quotient atlases. Differentiating the
section identity gives surjectivity on the actual tangent spaces.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ σ : Type} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d t : ℝ}
  {K : Subgroup (ι → Circle)} {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ}
  {W : σ → ι → ℤ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000


open Cutting.Hypertoric
variable [Fintype σ]
local notation "Δ" => (affineBalances U lam)
local notation "M" => (cutLocus L Δ d t)
local notation "Y" => (CutOrbit L Δ d t K)
open scoped Manifold
open Manifold

variable {Q F : Type} [TopologicalSpace Q] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {π : cutLocus L (affineBalances U lam) d t → Q} {Z : Set Q}
local notation "𝓥" => 𝓘(ℝ,F)
local notation "𝓑" => 𝓘(ℝ,σ → ℝ)

/-- Smoothness and surjectivity on each tangent space of the given atlas. -/
def OrbitAtlas.Submersive (J : OrbitAtlas π Z F) (μ : Q → (σ → ℝ)) : Prop :=
  letI := J.charts
  ContMDiff 𝓥 𝓑 ∞ (μ ∘ (Subtype.val : Z → Q)) ∧
    ∀ y : Z, Function.Surjective (mfderiv 𝓥 𝓑 (μ ∘ (Subtype.val : Z → Q)) y)

variable (hU : Function.Injective U) (e : CutOrbit L (affineBalances U lam) d t K ≃ₜ Q)
  (hπ : ∀ a, e (cutMk K a) = π a)

include hπ in
theorem residual_submersion (hL : Function.Injective L)
    (J : OrbitAtlas π (e.symm ⁻¹' regularCut L Δ d t K) F) :
    J.Submersive (residualMoment lam hU K ∘ e.symm) := by
  classical
  let _ := J.charts
  let S := e.symm ⁻¹' regularCut L Δ d t K
  let μ := residualMoment lam hU K ∘ e.symm
  let m := μ ∘ (Subtype.val : S → Q)
  have hμ (a : M) : μ (π a) = residualMoment lam hU K (cutMk K a) := by
    rw [← hπ]
    exact congrArg (residualMoment lam hU K) (e.symm_apply_apply _)
  have hm : ContMDiff 𝓥 𝓑 ∞ m := by
    intro x
    let b := chartAt F x
    obtain ⟨p,hp,he⟩ := (J.chart b (chart_mem_atlas F _)).lift (b x)
      (b.map_source (mem_chart_source F _))
    have hs : ContDiffAt ℝ ∞ (m ∘ b.symm) (b x) := by
      have h := ((residualLabel_smooth lam hU).comp balance_contDiff).contDiffAt
        |>.comp (b x) hp
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [he] with z hz
      exact (congrArg μ hz.symm).trans (hμ (p z))
    exact contMDiffAt_iff_source.mpr hs.contMDiffAt.contMDiffWithinAt
  refine ⟨hm,?_⟩
  intro y
  obtain ⟨a,ha⟩ := cutMk_surjective K (e.symm y.val)
  have ha' : π a = y.val := by rw [← hπ,ha,e.apply_symm_apply]
  have hr : RegularLevel (balance a.val) d :=
    (cutMk_mem_regularCut K a).mp (by rw [ha]; exact y.property)
  obtain ⟨p,hp,hs,he⟩ := residual_section hU hL K a (m y)
    (congrArg (residualMoment lam hU K) ha) hr
  let q := fun z => if h : π (p z) ∈ S then (⟨_,h⟩ : S) else y
  have hcont : ContinuousAt p (m y) :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hs.continuousAt
  have ho : IsOpen S := (isOpen_regularCut _ _ _ _ _).preimage e.symm.continuous
  have hπc : Continuous π := by
    rw [← show e ∘ cutMk K = π from funext hπ]
    exact e.continuous.comp (continuous_cutMk K)
  have hq : ∀ᶠ z in 𝓝 (m y), π (p z) = (q z).val := by
    have h₀ : π (p (m y)) ∈ S := by rw [hp,ha']; exact y.property
    filter_upwards [(hπc.continuousAt.comp hcont).eventually (ho.eventually_mem h₀)] with z hz
    simp only [q,dite_eq_left (show π (p z) ∈ S from hz)]
  have hq₀ : q (m y) = y :=
    Subtype.ext (hq.self_of_nhds.symm.trans ((congrArg π hp).trans ha'))
  have hdq := (J.smooth_iff q (m y)).mpr ⟨p,hs,hq⟩
  have hi : m ∘ q =ᶠ[𝓝 (m y)] id := by
    filter_upwards [he,hq] with z hz hz'
    exact (congrArg μ hz'.symm).trans ((hμ (p z)).trans hz)
  have hd := mfderiv_comp (m y) ((hm (q (m y))).mdifferentiableAt (by simp))
    (hdq.mdifferentiableAt (by simp))
  have hid : mfderiv 𝓑 𝓑 (m ∘ q) (m y) = ContinuousLinearMap.id ℝ (σ → ℝ) := by
    rw [mfderiv_eq_fderiv,hi.fderiv_eq,fderiv_id]
    rfl
  intro v
  refine ⟨mfderiv 𝓑 𝓥 q (m y) v,?_⟩
  have hv := DFunLike.congr_fun (hd.symm.trans hid) v
  simp only [ContinuousLinearMap.comp_apply] at hv
  rw [hq₀] at hv
  exact hv

end Cutting.Degeneration.Transport

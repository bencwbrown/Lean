module

public import Cutting.Degeneration.OrbitTangent
public import Cutting.Degeneration.MomentPairing
public import Cutting.Degeneration.TangentHamiltonian

/-!
# The moment map on the regular quotient manifold

A lift at the centre of an inverse chart suffices to prove smoothness.
At an interior point the known right inverse on representatives
projects to a local right inverse on the manifold.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff Manifold
open Manifold
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Nonempty ι] [Fintype σ] [DecidableEq σ] {n : ℕ}
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ}
variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {d : ℝ} {c : ι → ℂ}
variable {hL : Function.Injective L} {haxis : L (1,0) = c} {hc : ∀ i, c i ≠ 0}
variable {W : σ → ι → ℤ} (B : σ → ι → ℤ)
variable (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
  (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
variable {F : ℝ → cutLocus L (affineBalances U lam) d 1 → Ambient ι (Fin n)}
variable {H : CutFlow L (affineBalances U lam) d F}
variable {f : CutOrbit L (affineBalances U lam) d 1 (MonoidHom.ker (phaseMap W)) →
  CutOrbit L (affineBalances U lam) d 0 (MonoidHom.ker (phaseMap W))}
variable (h : CutTransport hL haxis hc (MonoidHom.ker (phaseMap W)) H f)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

local notation "Y" => regularCut L (affineBalances U lam) d 1 (MonoidHom.ker (phaseMap W))
local notation "𝓥" => 𝓘(ℝ,V)
local notation "𝓟" => ((σ → ℝ) × (Fin (n+1) → ℝ))
local notation "𝓚" => (MonoidHom.ker (phaseMap W))

variable (hU : Function.Injective U)

def regularMoments (lam : ι → ℤ) (hU : Function.Injective U)
    (f : CutOrbit L (affineBalances U lam) d 1 𝓚 →
      CutOrbit L (affineBalances U lam) d 0 𝓚) : regularCut L (affineBalances U lam) d 1 𝓚 → 𝓟 :=
  splitMoments lam hU f ∘ Subtype.val

def regularComponent (lam : ι → ℤ) (hU : Function.Injective U)
    (f : CutOrbit L (affineBalances U lam) d 1 𝓚 →
      CutOrbit L (affineBalances U lam) d 0 𝓚) (i : σ ⊕ Fin (n+1)) : regularCut L (affineBalances U lam) d 1 𝓚 → ℝ :=
  momentProjection i ∘ regularMoments lam hU f

include h hw hsplit in
theorem CutTransport.moments_smooth (J : OrbitAtlas (cutMk 𝓚) Y V) :
    letI := J.charts
    ContMDiff 𝓥 𝓘(ℝ,𝓟) ∞ (regularMoments lam hU f) := by
  let _ := J.charts
  intro x
  let e := chartAt V x
  obtain ⟨p,hp,he⟩ := (J.chart e (chart_mem_atlas V _)).lift (e x)
    (e.map_source (mem_chart_source V _))
  have hr : RegularLevel (balance (p (e x)).val) d := (cutMk_mem_regularCut 𝓚 _).mp
    (by rw [he.self_of_nhds]; exact (e.symm _).property)
  have hh := (h.plot_generators B hw hsplit hU p hp hr).1
  have hs : ContDiffAt ℝ ∞ (regularMoments lam hU f ∘ e.symm) (e x) :=
    hh.congr_of_eventuallyEq (he.mono fun _ hy => congrArg (splitMoments lam hU f) hy.symm)
  exact contMDiffAt_iff_source.mpr hs.contMDiffAt.contMDiffWithinAt

include h hw hsplit in
theorem CutTransport.component_smooth (J : OrbitAtlas (cutMk 𝓚) Y V) (i : σ ⊕ Fin (n+1)) :
    letI := J.charts
    ContMDiff 𝓥 𝓘(ℝ,ℝ) ∞ (regularComponent lam hU f i) := by
  let _ := J.charts
  exact (momentProjection i).contDiff.contMDiff.comp (h.moments_smooth B hw hsplit hU J)

omit [Nonempty ι] [Fintype σ] [DecidableEq σ] in
theorem regular_plot (J : OrbitAtlas (cutMk 𝓚) Y V) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p : P → cutLocus L (affineBalances U lam) d 1) {z : P} (y : Y)
    (hp : ContDiffAt ℝ ∞ (fun u => (p u).val) z) (hy : cutMk 𝓚 (p z) = y.val) :
    letI := J.charts
    ∃ q : P → Y, q z = y ∧ ContMDiffAt 𝓘(ℝ,P) 𝓥 ∞ q z ∧
      ∀ᶠ u in 𝓝 z, cutMk 𝓚 (p u) = (q u).val := by
  classical
  let _ := J.charts
  let q := fun u => if h : cutMk 𝓚 (p u) ∈ Y then (⟨_,h⟩ : Y) else y
  have hc : ContinuousAt p z :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hp.continuousAt
  have he : ∀ᶠ u in 𝓝 z, cutMk 𝓚 (p u) = (q u).val := by
    have hm : cutMk 𝓚 (p z) ∈ Y := hy.symm ▸ y.property
    filter_upwards [((continuous_cutMk 𝓚).continuousAt.comp hc).eventually
      ((isOpen_regularCut _ _ _ _ _).eventually_mem hm)] with u hu
    simp only [q,dite_eq_left (show cutMk 𝓚 (p u) ∈ Y from hu)]
  exact ⟨q,Subtype.ext (he.self_of_nhds.symm.trans hy),
    (J.smooth_iff q z).mpr ⟨p,hp,he⟩,he⟩

include h hw hsplit in
theorem CutTransport.moments_onto (J : OrbitAtlas (cutMk 𝓚) Y V) (y : Y) (hy : y.val ∈ sourceInterior f) :
    letI := J.charts
    Function.Surjective (mfderiv 𝓥 𝓘(ℝ,𝓟) (regularMoments lam hU f) y) := by
  let _ := J.charts
  let m := regularMoments lam hU f
  obtain ⟨a,ha⟩ := cutMk_surjective 𝓚 y.val
  obtain ⟨p,hp,he⟩ := h.polytope_section lam hU a ((h.sourceInterior_mk a).mp
    (by rwa [ha]))
  change p (splitMoments lam hU f (cutMk 𝓚 a)) = a at hp
  change ∀ᶠ z in 𝓝 (splitMoments lam hU f (cutMk 𝓚 a)),
    ContDiffAt ℝ ∞ (fun u => (p u).val) z ∧ splitMoments lam hU f (cutMk 𝓚 (p z)) = z at he
  rw [ha] at hp he
  obtain ⟨q,hq,hs,hl⟩ := regular_plot J p y he.self_of_nhds.1 (by rw [hp,ha])
  have hi : m ∘ q =ᶠ[𝓝 (m y)] id := by
    filter_upwards [he,hl] with z hz hz'
    exact (congrArg (splitMoments lam hU f) hz'.symm).trans hz.2
  have hd := mfderiv_comp (m y)
    ((h.moments_smooth B hw hsplit hU J (q (m y))).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  have hid : mfderiv 𝓘(ℝ,𝓟) 𝓘(ℝ,𝓟) (m ∘ q) (m y) = ContinuousLinearMap.id ℝ 𝓟 := by
    rw [mfderiv_eq_fderiv,hi.fderiv_eq,fderiv_id]
    rfl
  intro v
  refine ⟨mfderiv 𝓘(ℝ,𝓟) 𝓥 q (m y) v,?_⟩
  change q (m y) = y at hq
  have hv := DFunLike.congr_fun (hd.symm.trans hid) v
  simp only [ContinuousLinearMap.comp_apply] at hv
  rw [hq] at hv
  exact hv

end Cutting.Degeneration.Transport

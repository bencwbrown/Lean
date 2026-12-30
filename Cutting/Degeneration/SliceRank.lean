module

public import Cutting.Degeneration.CutDimension
public import Cutting.Degeneration.GaugeOrbitCurve
public import Cutting.Degeneration.NondegenerateProj
public import Cutting.Degeneration.CutIsotropic
public import Cutting.Degeneration.OrbitRetraction

/-!
# Rank of the normalisation on the regular locus

The retraction kills orbit velocities. Conversely, its differential
preserves the pulled back form on the level, so a vector that it
kills must be vertical. Its full range is already seen on the level
because it is idempotent.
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

variable [Fintype σ] {r : Ambient ι κ → Ambient ι κ} {O : Set (Ambient ι κ)}

namespace OrbitRetraction

omit [Fintype σ] in
theorem kills {a : cutLocus L A d t}
    (h : OrbitRetraction (cutMk (phaseMap W).ker) a r O)
    {v : Ambient ι κ} (hv : v ∈ gaugePlane W a.val) :
    fderiv ℝ r a.val v = 0 := by
  obtain ⟨p,hp,hd,he⟩ := gauge_curve a hv
  have h₀ : (p 0).val = a.val := congrArg Subtype.val hp
  have hh := (h.smooth.contDiffAt (h.openSet.mem_nhds h.base)).differentiableAt (by simp)
  have heq : (r ∘ fun s => (p s).val) =ᶠ[𝓝 0] fun _ => r a.val := by
    filter_upwards [hd.continuousAt.eventually (h.openSet.eventually_mem
      (show (p 0).val ∈ O by rw [hp]; exact h.base))] with s hs
    exact h.unique _ _ hs h.base (he s)
  exact (hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm).unique
    ((hasDerivAt_const (0 : ℝ) (r a.val)).congr_of_eventuallyEq heq)

variable {a : cutLocus L (affineBalances U lam) d t}

theorem image_tangent (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (h : OrbitRetraction (cutMk (phaseMap W).ker) a r O) (v : Ambient ι κ) :
    ReducedTangent L W a.val (fderiv ℝ r a.val v) ∧
      fderiv ℝ r a.val (fderiv ℝ r a.val v) = fderiv ℝ r a.val v := by
  classical
  let q := fun p => if hp : p ∈ O then (⟨r p,h.lands hp⟩ : cutLocus L _ d t) else a
  have he : (fun p => (q p).val) =ᶠ[𝓝 a.val] r :=
    (h.openSet.eventually_mem h.base).mono fun _ hp => by simp only [q,dite_eq_left hp]
  have hd := (h.smooth.contDiffAt (h.openSet.mem_nhds h.base)).differentiableAt (by simp)
  have ht := cut_plot_tangent hw q a.val (hd.congr_of_eventuallyEq he) v
  rw [he.fderiv_eq (𝕜 := ℝ),show (q a.val).val = a.val from he.self_of_nhds.trans h.fixed] at ht
  have hd' : DifferentiableAt ℝ r (r a.val) := by rwa [h.fixed]
  have hh : r ∘ r =ᶠ[𝓝 a.val] r := h.idempotent
  have he' := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp a.val hd' hd,h.fixed] at he'
  exact ⟨ht,DFunLike.congr_fun he' v⟩

variable [DecidableEq σ]

theorem kernel (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L) (hr : RegularLevel (balance a.val) d)
    (h : OrbitRetraction (cutMk (phaseMap W).ker) a r O)
    {v : Ambient ι κ} (hv : ReducedTangent L W a.val v) (hz : fderiv ℝ r a.val v = 0) :
    v ∈ gaugePlane W a.val := by
  classical
  let G := (phaseMap W).ker
  let S := graphPlane U L (graphLift hL a.val)
  obtain ⟨p,hp,hs,ht⟩ := full_cut_plot hw B hsplit hL a hr
  let P : S → Ambient ι κ := fun y => (p y).val
  have h₀ : P 0 = a.val := congrArg Subtype.val hp
  have hO : P 0 ∈ O := by rw [h₀]; exact h.base
  have hd : DifferentiableAt ℝ P 0 := hs.differentiableAt (by simp)
  let q := fun y => if hy : P y ∈ O then (⟨r (P y),h.lands hy⟩ : cutLocus L _ d t) else a
  have hm : ∀ᶠ y in 𝓝 0, P y ∈ O := hd.continuousAt.eventually (h.openSet.eventually_mem hO)
  have he : (fun y => (q y).val) =ᶠ[𝓝 0] r ∘ P :=
    hm.mono fun _ hy => by simp only [q,dite_eq_left hy,Function.comp_apply]
  have hd' := (h.smooth.contDiffAt (h.openSet.mem_nhds hO)).differentiableAt (by simp)
  have hq : ∀ᶠ y in 𝓝 0, cutMk G (p y) = cutMk G (q y) := by
    filter_upwards [hm] with y hy
    unfold q
    rw [dite_eq_left (show P y ∈ O from hy)]
    exact (h.orbit (p y) hy).symm
  obtain ⟨u,hu⟩ := (ht v).mp hv
  apply (cut_radical hL hr a.property.1 hv).mp
  intro w hw'
  obtain ⟨b,hb⟩ := (ht w).mp hw'
  have heq := cut_pullback_eq hw p q (x := 0) (by rwa [hp]) hd
    ((hd'.comp 0 hd).congr_of_eventuallyEq he) hq u b
  have hzero : fderiv ℝ (fun y => (q y).val) 0 u = 0 := by
    rw [he.fderiv_eq (𝕜 := ℝ),fderiv_comp _ hd' hd,ContinuousLinearMap.comp_apply,h₀]
    exact (congrArg (fderiv ℝ r a.val) hu).trans hz
  rw [hu,hb,hzero,flatForm_eq_metric (0 : Ambient ι κ),smul_zero,map_zero] at heq
  exact heq

theorem rank (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L) (hr : RegularLevel (balance a.val) d)
    (h : OrbitRetraction (cutMk (phaseMap W).ker) a r O) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ r a.val).toLinearMap) =
      2 * (Fintype.card σ + Fintype.card κ + 1) := by
  have hin (v) (hv : ReducedTangent L W a.val v) :
      ∃ u : graphPlane U L (graphLift hL a.val), u.val.1 = v := by
    obtain ⟨ha,hb⟩ := gauge_annihilator (p := a.val) (v := v) hw B hsplit
      (fun r c hr' => hv.2.2 _ ⟨r,c,hr',rfl⟩)
    exact graphPlane_mem hL hv.1 hv.2.1 ha hb
  refine graph_rank hw B hsplit hL a.property.1 hr _
    (fun u => ⟨?_,h.kills⟩) (fun v hv => hin v (gauge_tangent hL hr a.property.1 hv)) ?_
  · obtain ⟨p,hp,hs,hd⟩ := graphPlane_plot hL a hr
    have ht := cut_plot_tangent hw p 0 (hs.differentiableAt (by simp)) u
    rw [hd,hp] at ht
    exact h.kernel hw B hsplit hL hr ht
  intro v
  obtain ⟨ht,he⟩ := h.image_tangent hw v
  obtain ⟨u,hu⟩ := hin _ ht
  exact ⟨u,by rw [hu,he]⟩

end OrbitRetraction

end Cutting.Degeneration.Transport

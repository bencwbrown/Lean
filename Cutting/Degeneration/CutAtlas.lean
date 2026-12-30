module

public import Cutting.Degeneration.SliceRank
public import Cutting.Degeneration.LevelRetraction
public import Cutting.Degeneration.PhaseNormal
public import Cutting.Degeneration.PatchChart
public import Cutting.Degeneration.OpenCut

/-!
# The regular quotient as a smooth manifold

At each orbit choose an arbitrary representative. Combine the retraction
onto the moment equations with the local normalisation of compact phases,
then straighten the resulting retraction. All the slice spaces have the
same dimension, and the chart criterion is independent of the choices.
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

variable [Fintype σ] [DecidableEq σ]

abbrev CutModel (σ κ : Type) [Fintype σ] [Fintype κ] :=
  Fin (2 * (Fintype.card σ + Fintype.card κ + 1)) → ℝ

theorem regular_cut_atlas (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L) (lam : ι → ℤ) (d t : ℝ) :
    Nonempty (OrbitAtlas (cutMk (phaseMap W).ker)
      (regularCut L (affineBalances U lam) d t (phaseMap W).ker) (CutModel σ κ)) := by
  let G := (phaseMap W).ker
  apply orbit_atlas (cutMk G) (continuous_cutMk G)
  intro x
  obtain ⟨a,ha⟩ := cutMk_surjective G x.val
  have hr : RegularLevel (balance a.val) d :=
    (cutMk_mem_regularCut G _).mp (by rw [ha]; exact x.property)
  obtain ⟨s,hs,hd⟩ := level_retraction hL a hr
  obtain ⟨V,N,hV,hx,hN,hn,ho,hu⟩ := local_phase_normal W B hsplit a hr
  obtain ⟨O,h⟩ := OrbitRetraction.compose (π := cutMk G) (a := a) hs hd hV hx hN hn ho hu
  obtain ⟨P⟩ := h.patch (continuous_cutMk G)
    (isOpen_regularCut L (affineBalances U lam) d t G) hr
  obtain ⟨e,he,hc⟩ := P.chart (continuous_cutMk G) (cutMk_isOpenMap G) (cut_move G) x ha
  let T := LinearMap.range (fderiv ℝ (N ∘ s) a.val).toLinearMap
  let i : T ≃L[ℝ] CutModel σ κ :=
    ContinuousLinearEquiv.ofFinrankEq ((h.rank hw B hsplit hL hr).trans
      (Module.finrank_fin_fun ℝ).symm)
  exact ⟨e.transHomeomorph i.toHomeomorph,he,hc.change i⟩

end Cutting.Degeneration.Transport

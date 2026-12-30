module

public import Cutting.Degeneration.RegularCut

/-!
# Topology of the compact orbit projection

A constant unitary transformation moves any lift to a prescribed
representative. This also shows that the orbit projection is open.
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

theorem cut_move (K : Subgroup (ι → Circle)) (p q : cutLocus L A d t)
    (he : cutMk K p = cutMk K q) :
    ∃ (g : cutLocus L A d t → cutLocus L A d t) (R : Ambient ι κ →L[ℝ] Ambient ι κ),
      g p = q ∧ (∀ a, (g a).val = R a.val) ∧ (∀ a, cutMk K (g a) = cutMk K a) := by
  obtain ⟨r,hr,γ,h⟩ := (cutMk_eq K p q).mp he
  exact ⟨phaseCut (r,γ,γ), rotateAmbient κ (fun i => r i) γ γ,
    Subtype.ext h,fun _ => rfl,fun a => ((cutMk_eq K _ _).mpr ⟨r,hr,γ,rfl⟩).symm⟩

theorem cutMk_isOpenMap (K : Subgroup (ι → Circle)) :
    IsOpenMap (cutMk (L := L) (A := A) (d := d) (s := t) K) := by
  intro S hS
  apply (cutMk_isQuotientMap K).isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q,hq,he⟩
  obtain ⟨g,R,hg,hR,hπ⟩ := cut_move K p q he.symm
  have hc : Continuous g := Topology.IsInducing.subtypeVal.continuous_iff.mpr (by
    have hh : Subtype.val ∘ g = R ∘ Subtype.val := funext hR
    rw [hh]
    exact R.continuous.comp continuous_subtypeVal)
  filter_upwards [hc.continuousAt.eventually (hS.eventually_mem (show g p ∈ S by rwa [hg]))]
    with a ha
  exact ⟨g a,ha,hπ a⟩

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.WallRank
public import Cutting.Degeneration.RegularCriterion
public import Cutting.Degeneration.CutOrbit

/-!
# Detecting positive-time rank on the original fibre

The core section realizes every allowed balance and makes both entries
of each vanishing row zero. At these points surjectivity therefore tests
exactly the simultaneous row conditions needed in the entire family.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Cutting.Hypertoric

variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d s : ℝ}

theorem cut_slack {p : Ambient ι κ} (h : p ∈ cutLocus L A d s) :
    realSlack (balance p) ≤ d := by
  obtain ⟨b,hp,hu⟩ := h.1.1.1
  exact (graph_fibre_nonempty_iff L _ _ p.1).mp
    ⟨(p,b), (graphJoint_iff _).mpr ⟨hp, (link_zero_iff _).mpr hu, rfl, h.1.1.2.2⟩, rfl⟩

/-- No rank hypothesis is needed at balances beyond the cutting level. -/
theorem wallRank_iff_rank_at_one (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d : ℝ) :
    WallRank L (A ∩ {ℓ | realSlack ℓ ≤ d}) ↔
      ∀ x : Graph ι κ, x.1 ∈ cutLocus L A d 1 → wallEq L x = 0 →
        Function.Surjective (wallD L x) := by
  constructor
  · intro h x hx _
    apply wallD_surjective h ⟨hx.2, cut_slack hx⟩
    simp [hx.1.2]
  · intro h ℓ hℓ y
    let x := corePoint κ ℓ d 1
    obtain ⟨hp,ht,hm,hd⟩ := (graphJoint_iff x).mp (corePoint_mem L hℓ.2 1)
    have hx : x.1 ∈ cutLocus L A d 1 :=
      ⟨⟨⟨⟨x.2,hp,(link_zero_iff x).mp ht⟩, rfl,hd⟩,by simp [x,corePoint]⟩,hm.symm ▸ hℓ.1⟩
    have he : wallEq L x = 0 := Prod.ext (sub_eq_zero.mpr hp) ht
    obtain ⟨V,hV⟩ := h x hx he (-y,0)
    rw [wallD_apply] at hV
    refine ⟨V.2, fun i hi => ?_⟩
    have hz := coreEntry_zero (le_refl (0 : ℝ))
    simpa [x,corePoint,hi,hz] using congrFun (congrArg Prod.fst hV) i

end Cutting.Degeneration.Transport


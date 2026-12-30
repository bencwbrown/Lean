module

public import Cutting.Degeneration.StageProjection
public import Cutting.Degeneration.OriginalCutLevel

/-!
# From reduction in stages to the simultaneous cut

The comparison inserts the parameter one and the zero transverse
component. These coordinates are forced throughout the source fibre.
The insertion intertwines the two actions. Since the projections are
quotient maps and determine the same equivalence relation, this gives
a homeomorphism without any assumption on stabilisers.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

private theorem same_fibres_homeo {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : X → Z}
    (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (he : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (f x) = g x := by
  choose r hr using hf.surjective
  choose s hs using hg.surjective
  have ha (x : X) : (g ∘ r) (f x) = g x := (he _ _).mp (hr (f x))
  have hb (x : X) : (f ∘ s) (g x) = f x := (he _ _).mpr (hs (g x))
  have hc : Continuous (g ∘ r) :=
    hf.continuous_iff.mpr (by rw [show (g ∘ r) ∘ f = g from funext ha]; exact hg.continuous)
  have hd : Continuous (f ∘ s) :=
    hg.continuous_iff.mpr (by rw [show (f ∘ s) ∘ g = f from funext hb]; exact hf.continuous)
  exact ⟨⟨⟨g ∘ r,f ∘ s,fun y => (hb (r y)).trans (hr y),
    fun z => (ha (s z)).trans (hs z)⟩,hc,hd⟩,ha⟩

variable {ι σ κ : Type} [Fintype ι] [Fintype σ] [Fintype κ]
  (W : σ → ι → ℤ) {L : Axis κ →L[ℂ] (ι → ℂ)}
  (e : (σ → ℂ) ≃ₗ[ℂ] Axis κ)
  (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (normalMap W v i : ℂ))
  {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- Smooth ambient extensions of both comparison maps on the levels. -/
def stageInsert (κ : Type) (p : StageAmbient ι) : Ambient ι κ :=
  (1,p.1.1,p.1.2,0,p.2)

def stageForget (p : Ambient ι κ) : StageAmbient ι :=
  ((p.2.1,p.2.2.1),p.2.2.2.2)

theorem stageInsert_smooth : ContDiff ℝ ∞ (stageInsert (ι := ι) κ) := by
  unfold stageInsert
  fun_prop

theorem stageForget_smooth : ContDiff ℝ ∞ (stageForget (ι := ι) (κ := κ)) := by
  unfold stageForget
  fun_prop

omit [Fintype σ] in
theorem stageInsert_act (g : stageGroup W) (p : StageAmbient ι) :
    stageInsert κ (stageAct W g p) =
      rotateAmbient κ (fun i => g.1.val i) g.2 g.2 (stageInsert κ p) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
  change (0 : κ → ℂ) = (g.2 : ℂ) • (0 : κ → ℂ)
  rw [smul_zero]

def stageEmbed (lam : ι → ℤ) (d : ℝ) :
    originalLevel W lam d ≃ₜ cutLocus L (affineBalances (normalMap W) lam) d 1 where
  toFun a := ⟨stageInsert κ a.val,(combinedCutMoment_iff e he lam d _).mp a.property⟩
  invFun b := ⟨stageForget b.val,((originalCutLevel_iff e he lam d _).mp b.property).2.2⟩
  left_inv _ := rfl
  right_inv b := by
    obtain ⟨ht,hu,_⟩ := (originalCutLevel_iff e he lam d _).mp b.property
    exact Subtype.ext (Prod.ext ht.symm (Prod.ext rfl (Prod.ext rfl (Prod.ext hu.symm rfl))))
  continuous_toFun := continuous_induced_rng.mpr
    (stageInsert_smooth.continuous.comp continuous_subtypeVal)
  continuous_invFun := continuous_induced_rng.mpr
    (stageForget_smooth.continuous.comp continuous_subtypeVal)

theorem stageEmbed_mk (a : originalLevel W lam d) :
    (stageEmbed W e he lam d a).val = stageInsert κ a.val := rfl

theorem stageEmbed_symm_mk (b : cutLocus L (affineBalances (normalMap W) lam) d 1) :
    ((stageEmbed W e he lam d).symm b).val = stageForget b.val := rfl

theorem stageMk_eq_cutMk_iff (a b : originalLevel W lam d) :
    stageMk W a = stageMk W b ↔
      cutMk (phaseMap W).ker (stageEmbed W e he lam d a) =
        cutMk (phaseMap W).ker (stageEmbed W e he lam d b) := by
  rw [stageMk_eq,cutMk_eq,stageEmbed_mk,stageEmbed_mk]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g.1.val,g.1.property,g.2,?_⟩
    rw [← stageInsert_act W g,hg]
  · rintro ⟨r,hr,γ,hγ⟩
    let g : stageGroup W := (⟨r,hr⟩,γ)
    have hh : stageInsert κ (stageAct W g a.val) = stageInsert κ b.val :=
      (stageInsert_act W g a.val).trans hγ
    exact ⟨g,congrArg stageForget hh⟩

theorem stage_descent (lam : ι → ℤ) (d : ℝ) :
    ∃ j : StagedCut W lam d ≃ₜ CutOrbit L (affineBalances (normalMap W) lam) d 1 (phaseMap W).ker,
      ∀ a, j (stageMk W a) = cutMk (phaseMap W).ker (stageEmbed W e he lam d a) :=
  same_fibres_homeo (stageMk_isOpenQuotientMap W).isQuotientMap
    ((cutMk_isQuotientMap (phaseMap W).ker).comp (stageEmbed W e he lam d).isQuotientMap)
    (stageMk_eq_cutMk_iff W e he)

/-- The comparison on the whole cut, including the nonfree orbits. -/
def stagedCutHomeo (lam : ι → ℤ) (d : ℝ) :
    StagedCut W lam d ≃ₜ CutOrbit L (affineBalances (normalMap W) lam) d 1 (phaseMap W).ker :=
  (stage_descent W e he lam d).choose

theorem stagedCutHomeo_mk (a : originalLevel W lam d) :
    stagedCutHomeo W e he lam d (stageMk W a) =
      cutMk (phaseMap W).ker (stageEmbed W e he lam d a) :=
  (stage_descent W e he lam d).choose_spec a

theorem stagedCutHomeo_symm_mk (a : cutLocus L (affineBalances (normalMap W) lam) d 1) :
    (stagedCutHomeo W e he lam d).symm (cutMk (phaseMap W).ker a) =
      stageMk W ((stageEmbed W e he lam d).symm a) := by
  apply (stagedCutHomeo W e he lam d).injective
  rw [Homeomorph.apply_symm_apply,stagedCutHomeo_mk,Homeomorph.apply_symm_apply]

end Cutting.Degeneration.Transport

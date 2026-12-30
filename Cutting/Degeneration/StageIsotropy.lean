module

public import Cutting.Degeneration.StageProjection
public import Cutting.Degeneration.StageExp

/-!
# Stabiliser exact sequence for reduction in stages

The stabiliser of a point on the first quotient can contain rotations
which move its representative. Such a rotation becomes a simultaneous
stabiliser after a compensating K transformation. All compensating
transformations differ by the original K stabiliser.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Set Topology TopologicalSpace Filter

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def hyperIsotropy (x : hyperLevel W lam) : Subgroup (phaseMap W).ker where
  carrier := {k | hyperTurn W (k,1) x = x}
  one_mem' := hyperTurn_one W x
  mul_mem' := by
    intro k l hk hl
    change hyperTurn W (k,1) x = x at hk
    change hyperTurn W (l,1) x = x at hl
    have h := hyperTurn_mul W (k,1) (l,1) x
    simpa [hl,hk] using h
  inv_mem' := by
    intro k hk
    change hyperTurn W (k,1) x = x at hk
    have h := hyperTurn_mul W (k⁻¹,1) (k,1) x
    exact (by simpa [hk] using h.symm : hyperTurn W (k⁻¹,1) x = hyperTurn W (1,1) x).trans
      (hyperTurn_one W x)

def circleIsotropy (x : rotatedLevel W lam d) : Subgroup Circle where
  carrier := {γ | levelRotate W γ x = x}
  one_mem' := levelRotate_one W x
  mul_mem' := by
    intro γ δ hγ hδ
    exact (levelRotate_mul W γ δ x).trans ((congrArg (levelRotate W γ) hδ).trans hγ)
  inv_mem' := by
    intro γ hγ
    change levelRotate W γ x = x at hγ
    have h := levelRotate_mul W γ⁻¹ γ x
    simpa [hγ,levelRotate_one] using h.symm

def simultaneousIsotropy (p : originalLevel W lam d) : Subgroup (stageGroup W) where
  carrier := {g | stageAct W g p.val = p.val}
  one_mem' := stageAct_one W p.val
  mul_mem' := by
    intro g h hg hh
    exact (stageAct_mul W g h p.val).trans ((congrArg (stageAct W g) hh).trans hg)
  inv_mem' := by
    intro g hg
    change stageAct W g p.val = p.val at hg
    have h := stageAct_mul W g⁻¹ g p.val
    simpa [hg,stageAct_one] using h.symm

variable (p : originalLevel W lam d)

theorem stage_kernel_iff (k : (phaseMap W).ker) :
    (k,1) ∈ simultaneousIsotropy W p ↔ k ∈ hyperIsotropy W (firstPair W p) := by
  constructor
  · intro hk
    change stageAct W (k,1) p.val = p.val at hk
    have hb := congrArg Prod.fst hk
    exact Subtype.ext hb
  · intro hk
    change hyperTurn W (k,1) (firstPair W p) = firstPair W p at hk
    exact Prod.ext (congrArg Subtype.val hk) (by simp [stageAct])

def stageStabInclusion :
    hyperIsotropy W (firstPair W p) →* simultaneousIsotropy W p where
  toFun k := ⟨(k.val,1),(stage_kernel_iff W p k.val).mpr k.property⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (one_mul _).symm)

def stageStabProjection :
    simultaneousIsotropy W p →* circleIsotropy W (firstStage W p) where
  toFun g := ⟨g.val.2,(levelRotate_firstStage_iff W g.val.2 p p).mpr ⟨g.val.1,g.property⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem stageStab_exact :
    Function.Injective (stageStabInclusion W p) ∧
    (stageStabInclusion W p).range = (stageStabProjection W p).ker ∧
    Function.Surjective (stageStabProjection W p) := by
  refine ⟨fun _ _ h => Subtype.ext (congrArg (fun g => g.val.1) h),?_,?_⟩
  · ext g
    constructor
    · rintro ⟨k,rfl⟩
      rfl
    · intro hg
      have h : g.val.2 = 1 := congrArg Subtype.val (show stageStabProjection W p g = 1 from hg)
      have h' : (g.val.1,1) = g.val := Prod.ext rfl h.symm
      exact ⟨⟨g.val.1,(stage_kernel_iff W p _).mp (h'.symm ▸ g.property)⟩,Subtype.ext h'⟩
  · intro γ
    obtain ⟨k,hk⟩ := (levelRotate_firstStage_iff W γ.val p p).mp γ.property
    exact ⟨⟨(k,γ.val),hk⟩,rfl⟩

private theorem fixed_support (g : simultaneousIsotropy W p) :
    (g.val.1.val,g.val.2) ∈ cutStabiliser W p.val := by
  have h : stageAct W g.val p.val = p.val := g.property
  refine ⟨g.val.1.property,fun i hi => ?_,fun i hi => ?_,fun hy => ?_⟩
  · have hz : (g.val.1.val i : ℂ) * p.val.1.1 i = p.val.1.1 i :=
      congrArg (fun q => q.1.1 i) h
    exact Circle.ext (mul_right_cancel₀ hi (hz.trans (one_mul _).symm))
  · have hw : (g.val.2 : ℂ) / g.val.1.val i * p.val.1.2 i = p.val.1.2 i :=
      congrArg (fun q => q.1.2 i) h
    have he : (g.val.2 : ℂ) / g.val.1.val i = 1 :=
      mul_right_cancel₀ hi (hw.trans (one_mul _).symm)
    exact Circle.ext (by simpa using ((div_eq_iff (Circle.coe_ne_zero _)).mp he).symm)
  · have he : (g.val.2 : ℂ) * p.val.2 = p.val.2 := congrArg Prod.snd h
    exact Circle.ext (mul_right_cancel₀ hy (he.trans (one_mul _).symm))

theorem simultaneousIsotropy_finite (h : CombinedCutRegular (normalMap W) lam d) :
    Finite (simultaneousIsotropy W p) := by
  have : Finite (cutStabiliser W p.val) :=
    h.finite_stabiliser W (normalMap_apply W) p.property
  let f : simultaneousIsotropy W p → cutStabiliser W p.val :=
    fun g => ⟨(g.val.1.val,g.val.2),fixed_support W p g⟩
  exact Finite.of_injective f fun _ _ he =>
    Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun g => g.val.1) he))
      (congrArg (fun g => g.val.2) he))

theorem circleIsotropy_finite (h : CombinedCutRegular (normalMap W) lam d)
    (x : rotatedLevel W lam d) : Finite (circleIsotropy W x) := by
  obtain ⟨a,rfl⟩ := (firstStage_isOpenQuotientMap W).surjective x
  have := simultaneousIsotropy_finite W a h
  exact Finite.of_surjective _ (stageStab_exact W a).2.2

/-- Zero angular velocity at each nonzero pair forces the entire
velocity in the kernel torus to vanish. This uses only regularity
of the original hyperkähler parameter. -/
theorem hyperLie_support (h : HyperDualRegular (normalMap W) lam)
    (x : hyperLevel W lam) (r : hyperLie (normalMap W))
    (hz : ∀ i, x.val.1 i ≠ 0 → r.val i = 0)
    (hw : ∀ i, x.val.2 i ≠ 0 → r.val i = 0) : r = 0 := by
  classical
  refine Subtype.ext (funext fun j => ?_)
  obtain ⟨b,hb⟩ := (hyperMoment_rank_iff (normalMap W) x.val).mp
    (hyperDualRegular_iff.mp h x.val x.property) (fun i => if i = j then 1 else 0)
  have hs := hyperLie_iff.mp r.property b
  have he (i : ι) : r.val i * normalMap W b i = r.val i * (if i = j then 1 else 0) := by
    by_cases h₁ : x.val.1 i = 0
    · by_cases h₂ : x.val.2 i = 0
      · rw [hb i h₁ h₂]
      · rw [hw i h₂,zero_mul,zero_mul]
    · rw [hz i h₁,zero_mul,zero_mul]
  simpa [he] using hs

/-- The K stabiliser is finite on the whole uncut hyperkähler level. -/
theorem hyperIsotropy_finite (h : HyperDualRegular (normalMap W) lam) (x : hyperLevel W lam) :
    Finite (hyperIsotropy W x) := by
  have : CompactSpace (phaseMap W).ker :=
    isCompact_iff_compactSpace.mp (phaseMap_ker_closed W).isCompact
  have hc : Continuous (fun k : (phaseMap W).ker => hyperTurn W (k,1) x) :=
    (hyperTurn_continuous W).comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have : CompactSpace (hyperIsotropy W x) :=
    isCompact_iff_compactSpace.mp (isClosed_eq hc continuous_const).isCompact
  have : DiscreteTopology (hyperIsotropy W x) := by
    refine discreteTopology_of_isOpen_singleton_one (isOpen_iff_mem_nhds.mpr ?_)
    rintro _ rfl
    let g : hyperIsotropy W x → stageGroup W := fun k => (k.val,1)
    have hg : Continuous g := continuous_subtypeVal.prodMk continuous_const
    have hl : ∀ᶠ k in 𝓝 (1 : hyperIsotropy W x), stageExp W (stageLog W (g k)) = g k :=
      (show Tendsto g (𝓝 1) (𝓝 1) from hg.continuousAt).eventually (stageExp_log W)
    filter_upwards [hl] with k hk
    let r := (stageLog W (g k)).1
    have hz (i : ι) (h₀ : k.val.val i = 1) : r.val i = 0 := by
      simp only [r,g,stageLog]
      split
      · simp [stageAngles,h₀]
      · rfl
    have hp : hyperTurn W (k.val,1) x = x := k.property
    have hr : r = 0 := by
      apply hyperLie_support W h x
      · intro i hi
        have he : (k.val.val i : ℂ) * x.val.1 i = x.val.1 i :=
          congrArg (fun y => y.val.1 i) hp
        exact hz i (Circle.ext (mul_right_cancel₀ hi (he.trans (one_mul _).symm)))
      · intro i hi
        have he : 1 / (k.val.val i : ℂ) * x.val.2 i = x.val.2 i := by
          simpa [hyperTurn,stageAct] using congrArg (fun y => y.val.2 i) hp
        have hq : 1 / (k.val.val i : ℂ) = 1 :=
          mul_right_cancel₀ hi (he.trans (one_mul _).symm)
        exact hz i (Circle.ext (by simpa using hq))
    have h₀ : stageLog W (g k) = 0 := Prod.ext hr Complex.arg_one
    rw [h₀,stageExp_zero] at hk
    exact Subtype.ext (congrArg Prod.fst hk.symm)
  exact finite_of_compact_of_discrete

end Cutting.Degeneration.Transport

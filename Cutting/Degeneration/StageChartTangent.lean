module

public import Cutting.Degeneration.SliceTangent
public import Cutting.Degeneration.StageAtlas
public import Cutting.Degeneration.CutPolytopeImage

/-!
# Tangent spaces of all three orbifold atlases

At each point of a chart, differentiate its parametrisation upstairs.
The hyperkähler chart divides by the kernel torus. The intermediate
chart leaves the circle direction in the tangent space. The final
chart divides out this last direction and recovers the same residual
differential as the simultaneous quotient.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ} (hi : Function.Injective (normalMap W))

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

local instance chartRangeClosed (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    IsClosed (U.range : Set (ι → ℝ)) := U.range.isClosed_of_finiteDimensional

section Hyper

variable (h : HyperRegular (normalMap W) lam) {p : hyperLevel W lam}
  (C : FiniteSlice (hyperAction W) (hyperLevel W lam) p (4 * Fintype.card σ))
  (z : C.coords.D)

omit [Fintype ι] in
theorem hyperLevel_at (p : hyperLevel W lam) (x : (ι → ℂ) × (ι → ℂ)) :
    x ∈ hyperLevel W lam ↔ hyperMoment (normalMap W) x = hyperMoment (normalMap W) p.val := by
  rw [show hyperMoment (normalMap W) p.val = _ from p.property]
  rfl

def hyperChartLift : (Fin (4 * Fintype.card σ) → ℝ) →ₗ[ℝ]
    hyperLevelTangent W (C.coords.lift z.val) :=
  C.tangentLift (hyperMoment (normalMap W)) (hyperMoment_smooth _) (hyperLevel_at W p) z

theorem hyperChartLift_apply (w : Fin (4 * Fintype.card σ) → ℝ) :
    (hyperChartLift W C z w).val = fderiv ℝ C.coords.lift z.val w := rfl

def hyperChartTangent : (Fin (4 * Fintype.card σ) → ℝ) ≃ₗ[ℝ]
    hyperOrbitTangent W (C.coords.lift z.val) :=
  C.quotientTangentEquiv (hyperAction_mem W) (hyperMoment (normalMap W))
    (hyperMoment_smooth _) (hyperLevel_at W p) z _ (hyperAction_velocity W _)
    (h _ (C.level (C.coords.back z.property)))
    (hyperExp_injective W h (C.level (C.coords.back z.property))) (hyper_dimension W hi)

theorem hyperChartTangent_apply (w : Fin (4 * Fintype.card σ) → ℝ) :
    hyperChartTangent W hi h C z w = Submodule.Quotient.mk (hyperChartLift W C z w) := rfl

end Hyper

variable (h : CombinedCutRegular (normalMap W) lam d) {p : originalLevel W lam d}

theorem originalLevel_at (p : originalLevel W lam d) (x : StageAmbient ι) :
    x ∈ originalLevel W lam d ↔
      combinedCutMoment (normalMap W) x = combinedCutMoment (normalMap W) p.val := by
  rw [show combinedCutMoment (normalMap W) p.val = _ from p.property]
  rfl

section Common

variable {A G : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CommGroup G] [TopologicalSpace G] {R : SliceAction (StageAmbient ι) A G}
  {m : ℕ} (C : FiniteSlice R (originalLevel W lam d) p m) (z : C.coords.D)

/-- Velocity on the simultaneous level, before dividing by either group. -/
def stageChartLift : (Fin m → ℝ) →ₗ[ℝ] originalLevelTangent W (C.coords.lift z.val) :=
  C.tangentLift (combinedCutMoment (normalMap W)) (combinedCutMoment_smooth _)
    (originalLevel_at W p) z

theorem stageChartLift_apply (w : Fin m → ℝ) :
    (stageChartLift W C z w).val = fderiv ℝ C.coords.lift z.val w := rfl

end Common

section Intermediate

variable (C : FiniteSlice (intermediateAction W) (originalLevel W lam d) p
    (4 * Fintype.card σ + 1)) (z : C.coords.D)

theorem intermediateChart_kernel :
    verticalSpace (originalLevelTangent W (C.coords.lift z.val))
      ((intermediateAction W).velocity (C.coords.lift z.val)) =
    (stageTangentProjection W (C.coords.lift z.val)).ker := by
  let hp := C.level (C.coords.back z.property)
  ext v
  rw [C.vertical_iff (combinedCutMoment (normalMap W)) z _ (fun _ => rfl),
    LinearMap.mem_ker,stageTangentProjection_eq_zero W hp]
  apply exists_congr
  intro a
  rw [intermediateAction_velocity,Subtype.ext_iff,originalLevelVelocity_apply]

/-- The tangent to the circle level in the product of the first quotient
with the line retains the infinitesimal circle motion. -/
def intermediateChartTangent : (Fin (4 * Fintype.card σ + 1) → ℝ) ≃ₗ[ℝ]
    (rotatedDifferential W (C.coords.lift z.val)).ker :=
  let hp := C.level (C.coords.back z.property)
  let e := C.quotientTangentEquiv (intermediateAction_mem W)
    (combinedCutMoment (normalMap W)) (combinedCutMoment_smooth _) (originalLevel_at W p)
    z ((intermediateAction W).velocity (C.coords.lift z.val)) (fun _ => rfl)
    (h _ hp) (intermediateExp_injective W h hp) (intermediate_dimension W hi)
  e.trans ((Submodule.quotEquivOfEq _ _ (intermediateChart_kernel W C z)).trans
    ((stageTangentProjection W _).quotKerEquivOfSurjective (stageTangentProjection_surjective W _)))

theorem intermediateChartTangent_apply (w : Fin (4 * Fintype.card σ + 1) → ℝ) :
    intermediateChartTangent W hi h C z w =
      stageTangentProjection W _ (stageChartLift W C z w) := by
  rw [intermediateChartTangent,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    FiniteSlice.quotientTangentEquiv_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end Intermediate

section Cut

variable (C : FiniteSlice (stageAction W) (originalLevel W lam d) p (4 * Fintype.card σ))
  (z : C.coords.D)

/-- The chart tangent in the simultaneous presentation. -/
def originalChartTangent : (Fin (4 * Fintype.card σ) → ℝ) ≃ₗ[ℝ]
    originalOrbitTangent W (C.coords.lift z.val) :=
  C.quotientTangentEquiv (stageAction_mem W) (combinedCutMoment (normalMap W))
    (combinedCutMoment_smooth _) (originalLevel_at W p) z _ (stageAction_velocity W _)
    (h _ (C.level (C.coords.back z.property)))
    (stageExp_injective W h (C.level (C.coords.back z.property))) (stage_dimension W hi)

theorem originalChartTangent_apply (w : Fin (4 * Fintype.card σ) → ℝ) :
    originalChartTangent W hi h C z w = Submodule.Quotient.mk (stageChartLift W C z w) := rfl

/-- The same chart tangent after reduction by the circle. -/
def stageChartTangent : (Fin (4 * Fintype.card σ) → ℝ) ≃ₗ[ℝ]
    stagedOrbitTangent W (C.level (C.coords.back z.property)) :=
  (originalChartTangent W hi h C z).trans (stageTangentEquiv W _)

theorem stageChartTangent_apply (w : Fin (4 * Fintype.card σ) → ℝ) :
    stageChartTangent W hi h C z w =
      Submodule.Quotient.mk (stageTangentProjection W _ (stageChartLift W C z w)) := by
  rw [stageChartTangent,LinearEquiv.trans_apply,originalChartTangent_apply,stageTangentEquiv_mk]

/-- Residual label in the uniformising coordinates of the cut. -/
def stageChartResidual : (Fin (4 * Fintype.card σ) → ℝ) → σ → ℝ :=
  residualLabel lam hi ∘ originalBalance ∘ C.coords.lift

theorem stageChartResidual_smooth :
    ContDiffAt ℝ ∞ (stageChartResidual W hi C) z.val :=
  (balanceInverse hi).toContinuousLinearMap.contDiff.contDiffAt.comp z.val
    ((originalBalance_smooth.contDiffAt.comp z.val
      (C.coords.lift_smooth z.val z.property)).sub contDiffAt_const)

/-- The affine translation of the level drops out on differentiation. -/
theorem stageChartResidual_fderiv (w : Fin (4 * Fintype.card σ) → ℝ) :
    fderiv ℝ (stageChartResidual W hi C) z.val w =
      stagedResidualDifferential W (C.level (C.coords.back z.property)) hi
        (stageChartTangent W hi h C z w) := by
  rw [stageChartTangent_apply,stagedResidualDifferential_mk,stageChartLift_apply]
  have hd := ((originalBalance_smooth.differentiable (by simp)
    (C.coords.lift z.val)).hasFDerivAt.comp z.val
    ((C.coords.lift_smooth z.val z.property).differentiableAt (by simp)).hasFDerivAt)
  have he := (balanceInverse hi).toContinuousLinearMap.hasFDerivAt.comp z.val
    (hd.sub_const (fun i => (lam i : ℝ)))
  exact DFunLike.congr_fun he.fderiv w

include h in
theorem stageChartResidual_onto_iff :
    Function.Surjective (fderiv ℝ (stageChartResidual W hi C) z.val) ↔
      Function.Surjective (residualDifferential hi (C.coords.lift z.val)) := by
  rw [← stagedResidualDifferential_onto_iff W (C.level (C.coords.back z.property))]
  constructor
  · intro ho u
    obtain ⟨w,hw⟩ := ho u
    exact ⟨stageChartTangent W hi h C z w,(stageChartResidual_fderiv W hi h C z w).symm.trans hw⟩
  intro ho u
  obtain ⟨v,hv⟩ := ho u
  obtain ⟨w,rfl⟩ := (stageChartTangent W hi h C z).surjective v
  exact ⟨w,(stageChartResidual_fderiv W hi h C z w).trans hv⟩

include h in
/-- The regularity test on representatives gives a submersion in every
orbifold chart meeting the specified residual level. -/
theorem stageChartResidual_onto {x : σ → ℝ}
    (hr : ResidualQuotientRegular hi lam d x)
    (hx : originalBalance (C.coords.lift z.val) =
      fun i => normalMap W x i + (lam i : ℝ)) :
    Function.Surjective (fderiv ℝ (stageChartResidual W hi C) z.val) :=
  (stageChartResidual_onto_iff W hi h C z).mpr (hr.2 _ (C.level (C.coords.back z.property)) hx)


/-- The coordinate expression records exactly the required affine
balance level. -/
theorem stageChartResidual_eq (x : σ → ℝ) :
    stageChartResidual W hi C z.val = x ↔
      originalBalance (C.coords.lift z.val) = fun i => normalMap W x i + (lam i : ℝ) := by
  let b := originalBalance (C.coords.lift z.val)
  have he : (normalMap W).range.mkQ b = (normalMap W).range.mkQ (fun i => (lam i : ℝ)) :=
    congrArg (fun u => u.1.1) (show combinedCutMoment (normalMap W) (C.coords.lift z.val) =
      _ from C.level (C.coords.back z.property))
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq] at he
  obtain ⟨u,hu⟩ := he
  have hb : b = fun i => normalMap W u i + (lam i : ℝ) := by
    funext i
    simp [hu]
  change residualLabel lam hi b = x ↔ b = _
  constructor
  · rw [hb,residualLabel_apply]
    rintro rfl
    rfl
  · intro hx
    rw [hx,residualLabel_apply]

end Cut

section Global

/-- Residual moment on the entire cut obtained by reduction in stages. -/
def stagedResidualMoment (lam : ι → ℤ) (d : ℝ) (q : StagedCut W lam d) : σ → ℝ :=
  residualLabel lam hi (originalBalance ((stageMk_isOpenQuotientMap W).surjective q).choose.val)

theorem stagedResidualMoment_mk (p : originalLevel W lam d) :
    stagedResidualMoment W hi lam d (stageMk W p) = residualLabel lam hi (originalBalance p.val) := by
  unfold stagedResidualMoment
  congr 1
  obtain ⟨g,hg⟩ := (stageMk_eq W _ p).mp
    (((stageMk_isOpenQuotientMap W).surjective (stageMk W p)).choose_spec)
  rw [← hg]
  funext i
  simp [stageAct,originalBalance,coordMoment,Circle.normSq_coe]

theorem stagedResidualMoment_continuous : Continuous (stagedResidualMoment W hi lam d) := by
  apply (stageMk_isOpenQuotientMap W).isQuotientMap.continuous_iff.mpr
  simp only [Function.comp_def,stagedResidualMoment_mk]
  exact (residualLabel_continuous lam hi).comp
    (originalBalance_smooth.continuous.comp continuous_subtypeVal)

theorem stagedResidualMoment_chart
    (C : FiniteSlice (stageAction W) (originalLevel W lam d) p (4 * Fintype.card σ))
    (z : C.coords.D) :
    stagedResidualMoment W hi lam d (C.coordProj (stageMk W) z) =
      stageChartResidual W hi C z.val :=
  stagedResidualMoment_mk W hi ⟨C.coords.lift z.val,C.level (C.coords.back z.property)⟩

/-- Regular values in all the chosen orbifold charts are exactly the
ones detected by the tangent quotients of Part II. Both tests require
that the residual level be attained. -/
theorem stageChartRegular_iff (x : σ → ℝ) :
    ResidualQuotientRegular hi lam d x ↔
    (∃ p : originalLevel W lam d, ∃ z : ((stageOrbifold W hi h).chart p).coords.D,
      stageChartResidual W hi ((stageOrbifold W hi h).chart p) z.val = x) ∧
    ∀ p : originalLevel W lam d, ∀ z : ((stageOrbifold W hi h).chart p).coords.D,
      stageChartResidual W hi ((stageOrbifold W hi h).chart p) z.val = x →
      Function.Surjective
        (fderiv ℝ (stageChartResidual W hi ((stageOrbifold W hi h).chart p)) z.val) := by
  let B := stageOrbifold W hi h
  let c (q : originalLevel W lam d) : (B.chart q).coords.D :=
    ⟨(B.chart q).coords.read q.val,(B.chart q).coords.forward (B.chart q).center⟩
  have hc (q : originalLevel W lam d) :
      (B.chart q).coords.lift (c q).val = q.val := (B.chart q).coords.left (B.chart q).center
  constructor
  · intro hr
    refine ⟨?_,fun q z hz => stageChartResidual_onto W hi h _ z hr
      ((stageChartResidual_eq W hi _ z x).mp hz)⟩
    obtain ⟨u,hu,hx⟩ := hr.1
    let q : originalLevel W lam d := ⟨u,hu⟩
    refine ⟨q,c q,(stageChartResidual_eq W hi (B.chart q) (c q) x).mpr ?_⟩
    rw [hc]
    exact hx
  rintro ⟨⟨q,z,hz⟩,ho⟩
  refine ⟨⟨_,(B.chart q).level ((B.chart q).coords.back z.property),
    (stageChartResidual_eq W hi (B.chart q) z x).mp hz⟩,?_⟩
  intro u hu hx
  let r : originalLevel W lam d := ⟨u,hu⟩
  have he : stageChartResidual W hi (B.chart r) (c r).val = x := by
    rw [stageChartResidual_eq W hi (B.chart r) (c r),hc]
    exact hx
  have hh := (stageChartResidual_onto_iff W hi h (B.chart r) (c r)).mp (ho r (c r) he)
  rw [hc] at hh
  exact hh

end Global

end Cutting.Degeneration.Transport

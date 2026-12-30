module

public import Cutting.Degeneration.OrbitDifferential
public import Cutting.Degeneration.PartIIData
public import Cutting.Degeneration.FiniteStabiliser

/-!
# The compact action on the original coordinates

Keep the cutting line separate. This lets us take the hyperkähler
quotient first and compare its circle cut with the single quotient.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

abbrev StageAmbient (ι : Type) := ((ι → ℂ) × (ι → ℂ)) × ℂ
abbrev stageGroup := (phaseMap W).ker × Circle
abbrev stageLie := hyperLie (normalMap W) × ℝ

def hyperLevel (lam : ι → ℤ) : Set ((ι → ℂ) × (ι → ℂ)) :=
  {p | hyperMoment (normalMap W) p =
    ((normalMap W).range.mkQ (fun i => (lam i : ℝ)),0,0)}

def originalLevel (lam : ι → ℤ) (d : ℝ) : Set (StageAmbient ι) :=
  {p | combinedCutMoment (normalMap W) p =
    (((normalMap W).range.mkQ (fun i => (lam i : ℝ)),0,0),d)}

theorem originalLevel_iff (lam : ι → ℤ) (d : ℝ) (p : StageAmbient ι) :
    p ∈ originalLevel W lam d ↔ p.1 ∈ hyperLevel W lam ∧
      fibreRotationMoment p.1 + coordMoment p.2 = d :=
  Prod.mk.injEq .. |>.to_iff

def stageAct (g : stageGroup W) : StageAmbient ι →L[ℝ] StageAmbient ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => ((fun i => (g.1.val i : ℂ) * p.1.1 i,
      fun i => (g.2 : ℂ) / g.1.val i * p.1.2 i), (g.2 : ℂ) * p.2)
    map_add' := by intros; simp [mul_add,Prod.mk_add_mk,Pi.add_def]
    map_smul' := by intros; simp [Prod.smul_mk,Pi.smul_def,Complex.real_smul,mul_left_comm] }

omit [Fintype σ] in
theorem stageAct_one (p : StageAmbient ι) : stageAct W 1 p = p := by
  simp [stageAct]

omit [Fintype σ] in
theorem stageAct_mul (g h : stageGroup W) (p : StageAmbient ι) :
    stageAct W (g*h) p = stageAct W g (stageAct W h p) := by
  simp [stageAct,← div_mul_div_comm,mul_assoc]

omit [Fintype σ] in
theorem stageAct_continuous :
    Continuous (fun z : stageGroup W × StageAmbient ι => stageAct W z.1 z.2) := by
  change Continuous (fun z : stageGroup W × StageAmbient ι =>
    ((fun i => (z.1.1.val i : ℂ) * z.2.1.1 i,
      fun i => (z.1.2 : ℂ) / z.1.1.val i * z.2.1.2 i), (z.1.2 : ℂ) * z.2.2))
  have h (i : ι) : Continuous (fun z : stageGroup W × StageAmbient ι =>
      (z.1.1.val i : ℂ)) := continuous_subtypeVal.comp ((continuous_apply i).comp
        (continuous_subtypeVal.comp continuous_fst.fst))
  have hc : Continuous (fun z : stageGroup W × StageAmbient ι => (z.1.2 : ℂ)) :=
    continuous_subtypeVal.comp continuous_fst.snd
  exact ((continuous_pi fun i => (h i).mul ((continuous_apply i).comp continuous_snd.fst.fst)).prodMk
    (continuous_pi fun i => (hc.div (h i) (fun _ => Circle.coe_ne_zero _)).mul
      ((continuous_apply i).comp continuous_snd.fst.snd))).prodMk (hc.mul continuous_snd.snd)

omit [Fintype σ] in
theorem stageAct_rotation (g : stageGroup W) (p : StageAmbient ι) :
    fibreRotationMoment (stageAct W g p).1 = fibreRotationMoment p.1 := by
  simp [stageAct,fibreRotationMoment,coordMoment,Circle.normSq_coe]

theorem hyperAct_mem (g : stageGroup W) {p : (ι → ℂ) × (ι → ℂ)}
    (hp : p ∈ hyperLevel W lam) : (stageAct W g (p,0)).1 ∈ hyperLevel W lam := by
  have he (i : ι) : (g.1.val i : ℂ) * p.1 i * ((g.2 : ℂ) / g.1.val i * p.2 i) =
      (g.2 : ℂ) * (p.1 i * p.2 i) := by
    rw [mul_mul_mul_comm,mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
  simp only [hyperLevel,mem_ofPred_eq,hyperMoment,Prod.mk.injEq] at hp ⊢
  let Q := (normalMap W).range.mkQ
  let x := fun i => (p.1 i * p.2 i).re
  let y := fun i => (p.1 i * p.2 i).im
  have hr : Q x = 0 := hp.2.1
  have hi : Q y = 0 := hp.2.2
  refine ⟨?_,?_,?_⟩
  · simpa [stageAct,coordMoment,Complex.normSq_div,Circle.normSq_coe] using hp.1
  · simp only [stageAct,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,he]
    simp only [Complex.mul_re (g.2 : ℂ)]
    change Q ((g.2 : ℂ).re • x - (g.2 : ℂ).im • y) = 0
    simp [map_smul,hr,hi]
  · simp only [stageAct,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,he]
    simp only [Complex.mul_im (g.2 : ℂ)]
    change Q ((g.2 : ℂ).re • y + (g.2 : ℂ).im • x) = 0
    simp [map_smul,hr,hi]

theorem stageAct_mem (g : stageGroup W) {p : StageAmbient ι}
    (hp : p ∈ originalLevel W lam d) : stageAct W g p ∈ originalLevel W lam d := by
  rw [originalLevel_iff] at hp ⊢
  refine ⟨hyperAct_mem W g hp.1,?_⟩
  rw [stageAct_rotation]
  simpa [stageAct,coordMoment,Circle.normSq_coe] using hp.2

end Cutting.Degeneration.Transport

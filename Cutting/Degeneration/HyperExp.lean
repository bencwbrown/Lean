module

public import Cutting.Degeneration.StageIsotropy

/-!
# Local freeness on the full uncut level

Restrict the combined action to the subgroup with trivial cutting phase.
A stabilising phase must be one on every nonzero pair. Near the identity
its logarithm therefore lies in the annihilator of the normals and is
supported on the simultaneous zeros. Hyperkähler regularity allows us to
prescribe arbitrary values there, forcing this logarithm to vanish.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {p : (ι → ℂ) × (ι → ℂ)}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

def hyperLinear (k : (phaseMap W).ker) : ((ι → ℂ) × (ι → ℂ)) →L[ℝ] ((ι → ℂ) × (ι → ℂ)) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((stageAct W (k,1)).comp (ContinuousLinearMap.inl ℝ _ ℂ))

omit [Fintype σ] in
theorem hyperLinear_one (x : (ι → ℂ) × (ι → ℂ)) : hyperLinear W 1 x = x :=
  congrArg Prod.fst (stageAct_one W (x,0))

omit [Fintype σ] in
theorem hyperLinear_mul (g h : (phaseMap W).ker) (x : (ι → ℂ) × (ι → ℂ)) :
    hyperLinear W (g*h) x = hyperLinear W g (hyperLinear W h x) := by
  have e := congrArg Prod.fst (stageAct_mul W (g,1) (h,1) (x,0))
  rw [Prod.mk_mul_mk,one_mul] at e
  exact e

omit [Fintype σ] in
theorem hyperLinear_continuous :
    Continuous (fun z : (phaseMap W).ker × ((ι → ℂ) × (ι → ℂ)) => hyperLinear W z.1 z.2) :=
  ((stageAct_continuous W).comp ((continuous_fst.prodMk continuous_const).prodMk
    (continuous_snd.prodMk continuous_const))).fst

theorem hyperLinear_mem (g : (phaseMap W).ker) (hp : p ∈ hyperLevel W lam) :
    hyperLinear W g p ∈ hyperLevel W lam :=
  hyperAct_mem W (g,1) hp

def hyperExp (r : hyperLie (normalMap W)) : (phaseMap W).ker := (stageExp W (r,0)).1

def hyperLog (g : (phaseMap W).ker) : hyperLie (normalMap W) := (stageLog W (g,1)).1

theorem hyperExp_zero : hyperExp W 0 = 1 := congrArg Prod.fst (stageExp_zero W)

theorem hyperExp_continuous : Continuous (hyperExp W) :=
  ((stageExp_continuous W).comp (continuous_id.prodMk continuous_const)).fst

theorem hyperLog_one : hyperLog W 1 = 0 := congrArg Prod.fst (stageLog_one W)

theorem hyperLog_continuousAt : ContinuousAt (hyperLog W) 1 :=
  ((stageLog_continuousAt W).comp (f := fun g => (g,1))
    (continuous_id.prodMk continuous_const).continuousAt).fst

theorem hyperExp_log :
    ∀ᶠ g in 𝓝 (1 : (phaseMap W).ker), hyperExp W (hyperLog W g) = g := by
  have he : Tendsto (fun g : (phaseMap W).ker => (g,(1 : Circle))) (𝓝 1) (𝓝 1) :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact (he.eventually (stageExp_log W)).mono fun _ e => congrArg Prod.fst e

private theorem hyperExp_apply (r : hyperLie (normalMap W)) (x : (ι → ℂ) × (ι → ℂ)) :
    hyperLinear W (hyperExp W r) x = (stageAct W (stageExp W (r,0)) (x,0)).1 := by
  have e : (hyperExp W r, (1 : Circle)) = stageExp W (r,0) :=
    Prod.ext rfl Circle.exp_zero.symm
  change (stageAct W (hyperExp W r,1) (x,0)).1 = _
  rw [e]

theorem hyperExp_smooth :
    ContDiff ℝ ∞ (fun z : hyperLie (normalMap W) × ((ι → ℂ) × (ι → ℂ)) =>
      hyperLinear W (hyperExp W z.1) z.2) := by
  simp only [hyperExp_apply]
  exact ((stageExp_smooth W).comp ((contDiff_fst.prodMk contDiff_const).prodMk
    (contDiff_snd.prodMk contDiff_const))).fst

theorem hyperExp_fderiv (x : (ι → ℂ) × (ι → ℂ)) (v : hyperLie (normalMap W)) :
    fderiv ℝ (fun u => hyperLinear W (hyperExp W u) x) 0 v = hyperVertical x v := by
  have hd : DifferentiableAt ℝ (fun u => stageAct W (stageExp W u) (x,0)) 0 :=
    ((stageExp_smooth W).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0
  let i := ContinuousLinearMap.inl ℝ (hyperLie (normalMap W)) ℝ
  have he := (hd.hasFDerivAt.comp (f := i) 0 i.hasFDerivAt).fst
  simp only [hyperExp_apply]
  refine (DFunLike.congr_fun he.fderiv v).trans ?_
  change (fderiv ℝ (fun u => stageAct W (stageExp W u) (x,0)) 0 (v,0)).1 = _
  rw [stageExp_fderiv]
  simp [originalVertical,hyperVertical]

theorem hyperExp_injective (h : HyperRegular (normalMap W) lam) (hp : p ∈ hyperLevel W lam) :
    Function.Injective (fderiv ℝ (fun u => hyperLinear W (hyperExp W u) p) 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  rw [hyperExp_fderiv] at hv
  apply hyperLie_support W (hyperDualRegular_iff.mpr h) ⟨p,hp⟩
  · intro i hi
    have he : Complex.I * (v.val i : ℂ) * p.1 i = 0 := congrFun (congrArg Prod.fst hv) i
    simpa [hi,Complex.I_ne_zero] using he
  · intro i hi
    have he : Complex.I * ((-v.val i : ℝ) : ℂ) * p.2 i = 0 := congrFun (congrArg Prod.snd hv) i
    simpa [hi,Complex.I_ne_zero] using he

/-- The first quotient has finite stabilisers over its entire level. -/
theorem hyperLinear_finite (h : HyperRegular (normalMap W) lam) (hp : p ∈ hyperLevel W lam) :
    Set.Finite {g | hyperLinear W g p = p} := by
  let x : hyperLevel W lam := ⟨p,hp⟩
  have := hyperIsotropy_finite W (hyperDualRegular_iff.mpr h) x
  exact Set.finite_coe_iff.mp (Finite.of_injective
    (fun g : {g // hyperLinear W g p = p} =>
      (⟨g.val,Subtype.ext g.property⟩ : hyperIsotropy W x))
    (fun _ _ he => Subtype.ext (congrArg (fun g : hyperIsotropy W x => g.val) he)))

end Cutting.Degeneration.Transport

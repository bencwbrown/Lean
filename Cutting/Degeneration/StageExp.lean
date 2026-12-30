module

public import Cutting.Degeneration.StageAction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Lie algebra coordinates near the identity of the cutting group

For a phase in the compact kernel, the weighted sums of the principal
arguments are multiples of a full turn. Near the identity all these
sums vanish. Hence the arguments give a local inverse to the exponential
with values in the real kernel of the same matrix of normals.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

omit [Fintype σ] in
private theorem exp_weights (v : ι → ℝ) (j : σ) :
    Circle.exp (∑ i, (W j i : ℝ) * v i) = phaseMap W (fun i => Circle.exp (v i)) j := by
  classical
  rw [phaseMap_apply]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [Circle.exp_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Circle.exp_add, Circle.exp_intCast_mul, ih]

theorem stageExp_mem (r : hyperLie (normalMap W)) :
    (fun i => Circle.exp (r.val i)) ∈ (phaseMap W).ker := by
  apply MonoidHom.mem_ker.mpr
  funext j
  have h := (hyperLie_weights W (normalMap_apply W)).mp r.property j
  rw [← exp_weights,h,Circle.exp_zero]
  rfl

/-- Exponentiate angular velocities in radians. -/
def stageExp (v : stageLie W) : stageGroup W :=
  (⟨fun i => Circle.exp (v.1.val i),stageExp_mem W v.1⟩,Circle.exp v.2)

theorem stageExp_zero : stageExp W 0 = 1 := by
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) Circle.exp_zero
  exact Circle.exp_zero

theorem stageExp_add (v w : stageLie W) : stageExp W (v+w) = stageExp W v * stageExp W w :=
  Prod.ext (Subtype.ext (funext fun _ => Circle.exp_add _ _)) (Circle.exp_add _ _)

theorem stageExp_continuous : Continuous (stageExp W) := by
  unfold stageExp
  refine Continuous.prodMk (continuous_induced_rng.mpr ?_) ?_
  · exact continuous_pi fun i => Circle.exp.continuous.comp
      ((continuous_apply i).comp ((hyperLie (normalMap W)).subtypeL.continuous.comp continuous_fst))
  · exact Circle.exp.continuous.comp continuous_snd

def stageAngles (g : stageGroup W) (i : ι) : ℝ := Complex.arg (g.1.val i)

omit [Fintype σ] in
private theorem stageAngles_continuous : ContinuousAt (stageAngles W) 1 := by
  refine continuousAt_pi.mpr fun i => ?_
  let f := fun g : stageGroup W => (g.1.val i : ℂ)
  have hf : Continuous f := (continuous_subtypeVal.comp ((continuous_apply i).comp
    (continuous_subtypeVal.comp continuous_fst)))
  exact (Complex.continuousAt_arg (show f 1 ∈ Complex.slitPlane from
    Complex.one_mem_slitPlane)).comp hf.continuousAt

private theorem exp_arg (g : Circle) : Circle.exp (Complex.arg g) = g := by
  apply Subtype.ext
  rw [Circle.coe_exp]
  simpa using Complex.norm_mul_exp_arg_mul_I (g : ℂ)

private theorem arg_exp {a : ℝ} (ha : a ∈ Set.Ioo (-Real.pi) Real.pi) :
    Complex.arg (Circle.exp a) = a := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨ha.1,ha.2.le⟩

private theorem stageAngles_mem :
    ∀ᶠ g in 𝓝 (1 : stageGroup W), stageAngles W g ∈ hyperLie (normalMap W) := by
  simp only [hyperLie_weights W (normalMap_apply W)]
  refine eventually_all.mpr fun j => ?_
  let F := fun a : ι → ℝ => ∑ i, (W j i : ℝ) * a i
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i)
  have h0 : F (stageAngles W 1) = 0 := by simp [stageAngles,F]
  have hi : F (stageAngles W 1) ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [h0]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  filter_upwards [(hF.continuousAt.comp (stageAngles_continuous W)).eventually
    (isOpen_Ioo.mem_nhds hi)] with g hg
  have hker : phaseMap W g.1.val = 1 := g.1.property
  have he : Circle.exp (F (stageAngles W g)) = 1 := by
    have e : (fun i => Circle.exp (stageAngles W g i)) = g.1.val := funext fun i => exp_arg _
    change Circle.exp (∑ i, (W j i : ℝ) * stageAngles W g i) = 1
    rw [exp_weights,e,hker]
    rfl
  have ha := arg_exp (a := F (stageAngles W g)) hg
  rw [he,Circle.coe_one,Complex.arg_one] at ha
  exact ha.symm

/-- Principal arguments give Lie coordinates on a neighbourhood of one. -/
def stageLog (g : stageGroup W) : stageLie W := by
  classical
  exact (if h : stageAngles W g ∈ hyperLie (normalMap W) then ⟨stageAngles W g,h⟩ else 0,
    Complex.arg g.2)

private theorem stageLog_stageAngles {g : stageGroup W} (h : stageAngles W g ∈ hyperLie (normalMap W)) :
    (stageLog W g).1.val = stageAngles W g := by simp only [stageLog,dite_eq_left h]

theorem stageLog_one : stageLog W 1 = 0 := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [stageLog_stageAngles W (stageAngles_mem W).self_of_nhds]
    funext i
    simp [stageAngles]
  · exact Complex.arg_one

theorem stageLog_continuousAt : ContinuousAt (stageLog W) 1 := by
  have hs : ContinuousAt (fun g : stageGroup W => (stageLog W g).1) 1 :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      ((stageAngles_continuous W).congr ((stageAngles_mem W).mono fun _ h => (stageLog_stageAngles W h).symm))
  have hc : ContinuousAt (fun g : stageGroup W => (g.2 : ℂ)) 1 :=
    (continuous_subtypeVal.comp continuous_snd).continuousAt
  exact hs.prodMk ((Complex.continuousAt_arg (show (((1 : stageGroup W).2 : Circle) : ℂ) ∈ Complex.slitPlane from
    Complex.one_mem_slitPlane)).comp (f := fun g : stageGroup W => (g.2 : ℂ)) hc)

theorem stageExp_log :
    ∀ᶠ g in 𝓝 (1 : stageGroup W), stageExp W (stageLog W g) = g := by
  filter_upwards [stageAngles_mem W] with g hg
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (exp_arg _)
  change Circle.exp ((stageLog W g).1.val i) = _
  rw [stageLog_stageAngles W hg]
  exact exp_arg _

theorem stageLog_exp :
    ∀ᶠ v in 𝓝 (0 : stageLie W), stageLog W (stageExp W v) = v := by
  have h₀ : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩
  have hx : ∀ᶠ v in 𝓝 (0 : stageLie W), ∀ i, v.1.val i ∈ Set.Ioo (-Real.pi) Real.pi :=
    eventually_all.mpr fun i => ((continuous_apply i).comp
      ((hyperLie (normalMap W)).subtypeL.continuous.comp continuous_fst)).continuousAt h₀
  have hy : ∀ᶠ v in 𝓝 (0 : stageLie W), v.2 ∈ Set.Ioo (-Real.pi) Real.pi :=
    continuous_snd.continuousAt h₀
  filter_upwards [hx,hy] with v hv hv'
  have he : stageAngles W (stageExp W v) = v.1.val := funext fun i => arg_exp (hv i)
  have hm : stageAngles W (stageExp W v) ∈ hyperLie (normalMap W) := he.symm ▸ v.1.property
  exact Prod.ext (Subtype.ext ((stageLog_stageAngles W hm).trans he)) (arg_exp hv')

private theorem stageExp_apply (v : stageLie W) (p : StageAmbient ι) :
    stageAct W (stageExp W v) p =
      ((fun i => (Circle.exp (v.1.val i) : ℂ) * p.1.1 i,
        fun i => (Circle.exp (v.2 - v.1.val i) : ℂ) * p.1.2 i),
       (Circle.exp v.2 : ℂ) * p.2) := by
  simp only [Circle.exp_sub,Circle.coe_div]
  rfl

theorem stageExp_smooth :
    ContDiff ℝ ∞ (fun z : stageLie W × StageAmbient ι => stageAct W (stageExp W z.1) z.2) := by
  have hr (i : ι) : ContDiff ℝ ∞ (fun z : stageLie W × StageAmbient ι => z.1.1.val i) :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff.comp
      ((hyperLie (normalMap W)).subtypeL.contDiff.comp contDiff_fst.fst)
  have hγ : ContDiff ℝ ∞ (fun z : stageLie W × StageAmbient ι => z.1.2) := contDiff_fst.snd
  have hc : ContDiff ℝ ∞ (fun r : ℝ => (Circle.exp r : ℂ)) := by
    simp only [Circle.coe_exp]
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  simp only [stageExp_apply]
  refine ContDiff.prodMk (ContDiff.prodMk (contDiff_pi.mpr fun i => ?_)
    (contDiff_pi.mpr fun i => ?_)) ?_
  · exact (hc.comp (hr i)).mul (by fun_prop)
  · exact (hc.comp (hγ.sub (hr i))).mul (by fun_prop)
  · exact (hc.comp hγ).mul contDiff_snd.snd

private theorem exp_speed (r : ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => (Circle.exp (t * r) : ℂ) * z)
      (Complex.I * (r : ℂ) * z) 0 := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
    (r : ℂ)).mul_const Complex.I).cexp.mul_const z
  simpa [Circle.coe_exp, Complex.ofRealCLM_apply, mul_comm, mul_left_comm, mul_assoc] using h

theorem stageExp_fderiv (p : StageAmbient ι) (v : stageLie W) :
    fderiv ℝ (fun u => stageAct W (stageExp W u) p) 0 v = originalVertical p v := by
  have hd : DifferentiableAt ℝ (fun u => stageAct W (stageExp W u) p) 0 :=
    ((stageExp_smooth W).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0
  have h : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (zero_smul ℝ v).symm).unique ?_
  simp only [Function.comp_def,stageExp_apply,Prod.smul_fst,Prod.smul_snd,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,← mul_sub]
  exact ((hasDerivAt_pi.mpr fun i => exp_speed (v.1.val i) (p.1.1 i)).prodMk
    (hasDerivAt_pi.mpr fun i => exp_speed (v.2 - v.1.val i) (p.1.2 i))).prodMk
    (exp_speed v.2 p.2)

/-- Local freeness gives an injective orbit differential even when
the stabiliser has several elements. -/
theorem stageExp_injective {lam : ι → ℤ} {d : ℝ} {p : StageAmbient ι}
    (h : CombinedCutRegular (normalMap W) lam d) (hp : p ∈ originalLevel W lam d) :
    Function.Injective (fderiv ℝ (fun u => stageAct W (stageExp W u) p) 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  rw [stageExp_fderiv] at hv
  have cancel {r : ℝ} {z : ℂ} (he : Complex.I * (r : ℂ) * z = 0) :
      (r : ℂ) * z = 0 := by
    rw [mul_assoc] at he
    exact (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  obtain ⟨hr,hc⟩ := h.isotropy (p := p) (r := v.1.val) (c := v.2) hp
    (hyperLie_iff.mp v.1.property)
    (fun i => cancel (congrFun (congrArg (fun q => q.1.1) hv) i))
    (fun i => cancel (congrFun (congrArg (fun q => q.1.2) hv) i))
    (cancel (congrArg Prod.snd hv))
  exact Prod.ext (Subtype.ext hr) hc

end Cutting.Degeneration.Transport

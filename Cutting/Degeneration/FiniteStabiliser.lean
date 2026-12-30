module

public import Cutting.Degeneration.CutIsotropy
public import Cutting.Degeneration.HyperDual
public import Cutting.Degeneration.ResidualPhases
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Finite stabilisers on the original cut

Near the identity the weighted sums of principal arguments lie in
the interval (−π, π). Their exponentials are one on the kernel torus,
so they vanish there. A stabilising phase then gives an infinitesimal
stabiliser. The identity is therefore isolated in the stabiliser, and
compactness proves finiteness.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Filter Topology

variable {ι σ : Type} [Fintype ι]
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {d : ℝ}

/-- The stabiliser inside K times the cutting circle. On the support
of w the pair phase must equal the cutting phase. -/
def cutStabiliser (W : σ → ι → ℤ) (p : ((ι → ℂ) × (ι → ℂ)) × ℂ) :
    Subgroup ((ι → Circle) × Circle) where
  carrier := {g | g.1 ∈ (phaseMap W).ker ∧
    (∀ i, p.1.1 i ≠ 0 → g.1 i = 1) ∧
    (∀ i, p.1.2 i ≠ 0 → g.1 i = g.2) ∧
    (p.2 ≠ 0 → g.2 = 1)}
  one_mem' := by simp
  mul_mem' := by
    rintro g k ⟨hg, g₁, g₂, g₃⟩ ⟨hk, k₁, k₂, k₃⟩
    exact ⟨(phaseMap W).ker.mul_mem hg hk, fun i hi => by simp [g₁ i hi, k₁ i hi],
      fun i hi => by simp [g₂ i hi, k₂ i hi], fun hi => by simp [g₃ hi, k₃ hi]⟩
  inv_mem' := by
    rintro g ⟨hg, g₁, g₂, g₃⟩
    exact ⟨(phaseMap W).ker.inv_mem hg, fun i hi => by simp [g₁ i hi],
      fun i hi => by simp [g₂ i hi], fun hi => by simp [g₃ hi]⟩

private theorem cutStabiliser_closed (W : σ → ι → ℤ) (p : ((ι → ℂ) × (ι → ℂ)) × ℂ) :
    IsClosed (cutStabiliser W p : Set ((ι → Circle) × Circle)) := by
  change IsClosed {g : (ι → Circle) × Circle | g.1 ∈ (phaseMap W).ker ∧
    (∀ i, p.1.1 i ≠ 0 → g.1 i = 1) ∧
    (∀ i, p.1.2 i ≠ 0 → g.1 i = g.2) ∧
    (p.2 ≠ 0 → g.2 = 1)}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine ((phaseMap_ker_closed W).preimage continuous_fst).inter
    (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_snd
  · exact isClosed_iInter fun _ => isClosed_eq continuous_snd continuous_const

private theorem phase_exp_arg (g : Circle) : Circle.exp (Complex.arg g) = g := by
  apply Subtype.ext
  rw [Circle.coe_exp]
  simpa using Complex.norm_mul_exp_arg_mul_I (g : ℂ)

private theorem weighted_exp (W : σ → ι → ℤ) (g : ι → Circle) (j : σ) :
    Circle.exp (∑ i, (W j i : ℝ) * Complex.arg (g i)) = phaseMap W g j := by
  classical
  rw [phaseMap_apply]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [Circle.exp_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Circle.exp_add, Circle.exp_intCast_mul,
      phase_exp_arg, ih]

private theorem angles_in_kernel [Fintype σ] (W : σ → ι → ℤ)
    (p : ((ι → ℂ) × (ι → ℂ)) × ℂ) :
    ∀ᶠ g in 𝓝 (1 : cutStabiliser W p), ∀ j, ∑ i, (W j i : ℝ) * Complex.arg (g.val.1 i) = 0 := by
  refine eventually_all.mpr fun j => ?_
  let A := fun g : cutStabiliser W p => fun i => Complex.arg (g.val.1 i)
  let F := fun a : ι → ℝ => ∑ i, (W j i : ℝ) * a i
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i)
  have hA : ContinuousAt A 1 := by
    refine continuousAt_pi.mpr fun i => ?_
    let f := fun g : cutStabiliser W p => (g.val.1 i : ℂ)
    have hf : Continuous f := by unfold f; fun_prop
    exact (Complex.continuousAt_arg (show f 1 ∈ Complex.slitPlane from
      Complex.one_mem_slitPlane)).comp hf.continuousAt
  have h0 : F (A 1) = 0 := by simp [A, F]
  have hi : F (A 1) ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [h0]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  filter_upwards [(hF.continuousAt.comp hA).eventually (isOpen_Ioo.mem_nhds hi)] with g hg
  have hker : phaseMap W g.val.1 = 1 := g.property.1
  have he : Circle.exp (F (A g)) = 1 := (weighted_exp W g.val.1 j).trans (congrFun hker j)
  have ha : Complex.arg (Circle.exp (F (A g))) = F (A g) := by
    rw [Circle.coe_exp, Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨hg.1, hg.2.le⟩
  rw [he, Circle.coe_one, Complex.arg_one] at ha
  exact ha.symm

/-- The full compact stabiliser at each point on the original cut
is finite, even if some coordinate pairs vanish. -/
theorem CombinedCutRegular.finite_stabiliser [Fintype σ] (h : CombinedCutRegular U lam d)
    (W : σ → ι → ℤ) (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
    {p : ((ι → ℂ) × (ι → ℂ)) × ℂ}
    (hp : combinedCutMoment U p = ((U.range.mkQ (fun i => (lam i : ℝ)), 0, 0), d)) :
    Finite (cutStabiliser W p) := by
  have : CompactSpace (cutStabiliser W p) :=
    isCompact_iff_compactSpace.mp (cutStabiliser_closed W p).isCompact
  have : DiscreteTopology (cutStabiliser W p) := by
    refine discreteTopology_of_isOpen_singleton_one (isOpen_iff_mem_nhds.mpr ?_)
    rintro _ rfl
    filter_upwards [angles_in_kernel W p] with g hg
    let r := fun i => Complex.arg (g.val.1 i)
    let c := Complex.arg g.val.2
    have hr : r ∈ hyperLie U := (hyperLie_weights W hw).mpr hg
    obtain ⟨_, hz, hw', hy⟩ := g.property
    obtain ⟨hr', hc⟩ := h.isotropy (r := r) (c := c) hp (hyperLie_iff.mp hr)
      (fun i => by
        by_cases hi : p.1.1 i = 0
        · simp [hi]
        · simp [r, hz i hi])
      (fun i => by
        by_cases hi : p.1.2 i = 0
        · simp [hi]
        · simp [r, c, hw' i hi])
      (by
        by_cases hi : p.2 = 0
        · simp [hi]
        · simp [c, hy hi])
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact (phase_exp_arg _).symm.trans ((congrArg Circle.exp (congrFun hr' i)).trans
        Circle.exp_zero)
    · exact (phase_exp_arg _).symm.trans ((congrArg Circle.exp hc).trans Circle.exp_zero)
  exact finite_of_compact_of_discrete

end Cutting.Degeneration.Transport

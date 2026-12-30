module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Smooth solution of a small implicit step on a Banach space

We will apply the lemma to paths, with B the integral of the vector
field along the path. Writing the step size as a square makes the
derivative at scale zero the identity, including in the scale variable.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def stepMap (B : E → E) (z : ℝ × E) : ℝ × E :=
  z - z.1 • (z.1 • ((0 : ℝ), B z.2))

private theorem stepMap_deriv {B : E → E} {x : E} (h : ContDiffAt ℝ ∞ B x) :
    HasFDerivAt (stepMap B) (ContinuousLinearEquiv.refl ℝ (ℝ × E) : (ℝ × E) →L[ℝ] (ℝ × E))
      (0,x) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) ((0 : ℝ),x)
  have hb := (h.differentiableAt (by simp)).hasFDerivAt.comp ((0 : ℝ),x) hi.snd
  have hv := hi.fst.smul ((hasFDerivAt_const (0 : ℝ) ((0 : ℝ),x) (𝕜 := ℝ)).prodMk hb)
  have hz := hi.sub (hi.fst.smul hv)
  convert! hz using 1
  ext v <;> simp

/-- Solve q = y + c • B q near a prescribed y. One positive c works
on a whole neighbourhood, with all the returned q satisfying P. -/
theorem smooth_small_step [CompleteSpace E] {B : E → E} {x : E} {P : E → Prop}
    (h : ∀ᶠ v in 𝓝 x, P v ∧ ContDiffAt ℝ ∞ B v) :
    ∃ c : ℝ, 0 < c ∧ ∃ J : E → E,
      ∀ᶠ y in 𝓝 x, P (J y) ∧ ContDiffAt ℝ ∞ J y ∧ J y = y + c • B (J y) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let z : ℝ × E := (0,x)
  have he : stepMap B z = z := by simp [stepMap, z]
  have hv : ∀ᶠ w in 𝓝 z, P w.2 ∧ ContDiffAt ℝ ∞ (stepMap B) w := by
    filter_upwards [continuous_snd.continuousAt (x := z) |>.eventually h] with w hw
    exact ⟨hw.1, contDiffAt_id.sub (contDiffAt_fst.smul (contDiffAt_fst.smul
      (contDiffAt_const.prodMk (hw.2.comp w contDiffAt_snd))))⟩
  have hf := hv.self_of_nhds.2
  have hd := stepMap_deriv h.self_of_nhds.2
  let φ := hf.toOpenPartialHomeomorph (stepMap B) hd hn
  have hz : z ∈ φ.target := he ▸ hf.image_mem_toOpenPartialHomeomorph_target hd hn
  have hinv : (fderiv ℝ (stepMap B) z).IsInvertible :=
    ⟨_, hd.fderiv.symm⟩
  have hw : ∀ᶠ w in 𝓝 z, (fderiv ℝ (stepMap B) w).IsInvertible :=
    (hf.continuousAt_fderiv hn).eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem hinv)
  have hh : φ.symm z = z := by
    exact (congrArg φ.symm he.symm).trans (φ.left_inv (hf.mem_toOpenPartialHomeomorph_source hd hn))
  have hc : Tendsto φ.symm (𝓝 z) (𝓝 z) := by
    have hh' : Tendsto φ.symm (𝓝 z) (𝓝 (φ.symm z)) := φ.symm.continuousAt hz
    rwa [hh] at hh'
  have hall : ∀ᶠ w in 𝓝 z,
      P (φ.symm w).2 ∧ ContDiffAt ℝ ∞ φ.symm w ∧ stepMap B (φ.symm w) = w := by
    filter_upwards [φ.open_target.eventually_mem hz, hc.eventually hv, hc.eventually hw]
      with w ht hs hi
    obtain ⟨A,hA⟩ := hi
    have hD : HasFDerivAt (stepMap B) (A : (ℝ × E) →L[ℝ] (ℝ × E)) (φ.symm w) := by
      rw [hA]
      exact (hs.2.differentiableAt (by simp)).hasFDerivAt
    exact ⟨hs.1, φ.contDiffAt_symm ht hD hs.2, φ.right_inv ht⟩
  rw [show 𝓝 z = 𝓝 (0 : ℝ) ×ˢ 𝓝 x from nhds_prod_eq] at hall
  obtain ⟨a,ha,hq⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually hall.curry).exists
  refine ⟨a * a, mul_pos ha ha, fun y => (φ.symm (a,y)).2, ?_⟩
  filter_upwards [hq] with y hy
  refine ⟨hy.1, (hy.2.1.comp y (contDiffAt_const.prodMk contDiffAt_id)).snd, ?_⟩
  have h₁ := congrArg Prod.fst hy.2.2
  have h₂ := congrArg Prod.snd hy.2.2
  simp only [stepMap, Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero] at h₁
  simp only [stepMap, Prod.snd_sub, Prod.smul_snd, h₁, smul_smul] at h₂
  exact sub_eq_iff_eq_add.mp h₂

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.RegularNormal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Tangents at regular equations

The submersion chart lets us remove the normal displacement of a
straight line without changing its derivative at zero. This realises
every vector in the kernel by a curve in the same fibre.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem kernel_curve {g : E → F} (hg : ContDiff ℝ ∞ g) {x v : E}
    (hs : Function.Surjective (fderiv ℝ g x)) (hv : fderiv ℝ g x v = 0) :
    ∃ p : ℝ → E, p 0 = x ∧ HasDerivAt p v 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), g (p t) = g x := by
  obtain ⟨φ,hx,hφ,hf,hi⟩ := regularNormal hg x hs
  let l : ℝ → E := fun t => x + t • v
  have hl : HasDerivAt l v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have h0 : l 0 = x := by simp [l]
  have hu := hl.continuousAt.eventually (φ.open_source.eventually_mem (h0.symm ▸ hx : l 0 ∈ φ.source))
  have hdf := ((hf.contDiffAt (φ.open_source.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hdi := ((hi.contDiffAt (φ.open_target.mem_nhds (φ.map_source hx))).differentiableAt
    (by simp)).hasFDerivAt
  have hd := hdf.comp_hasDerivAt_of_eq 0 hl h0.symm
  let w := fderiv ℝ φ x v
  have hfst : w.1 = 0 := by
    have h₁ : HasDerivAt (fun t => (φ (l t)).1) w.1 0 :=
      (ContinuousLinearMap.fst ℝ F (fderiv ℝ g x).ker).hasFDerivAt.comp_hasDerivAt 0 hd
    have h₂ := ((hg.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hl h0.symm
    exact (h₁.unique (h₂.congr_of_eventuallyEq (hu.mono fun t ht => hφ _ ht))).trans hv
  let b := fun t => (g x, (φ (l t)).2)
  have hb : HasDerivAt b w 0 := by
    have h₂ : HasDerivAt (fun t => (φ (l t)).2) w.2 0 :=
      (ContinuousLinearMap.snd ℝ F (fderiv ℝ g x).ker).hasFDerivAt.comp_hasDerivAt 0 hd
    have h₁ : HasDerivAt (fun _ : ℝ => g x) w.1 0 := hfst.symm ▸ hasDerivAt_const 0 (g x)
    exact h₁.prodMk h₂
  have hb0 : b 0 = φ x := by simp [b,h0,← hφ x hx]
  refine ⟨φ.symm ∘ b, by rw [Function.comp_apply,hb0,φ.left_inv hx],?_,?_⟩
  · have ha := hdi.comp_hasDerivAt_of_eq 0 hd (by simp [h0])
    have he := hl.unique (ha.congr_of_eventuallyEq (hu.mono fun _ ht => (φ.left_inv ht).symm))
    exact he.symm ▸ hdi.comp_hasDerivAt_of_eq 0 hb hb0.symm
  · have ht : b 0 ∈ φ.target := hb0.symm ▸ φ.map_source hx
    filter_upwards [hb.continuousAt.eventually (φ.open_target.eventually_mem ht)] with t ht'
    exact (hφ _ (φ.map_target ht')).symm.trans (congrArg Prod.fst (φ.right_inv ht'))

end Cutting.Degeneration.Transport

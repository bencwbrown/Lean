module

public import Cutting.Degeneration.KernelCurve
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Simultaneous realisation of tangent vectors

At a regular point, use the inverse submersion chart on the affine
approximation to the chart itself. The resulting parametrisation has
identity differential and linearises all the equations simultaneously.
Restricting to the kernel then gives a single smooth plot in the fibre.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem linear_plot {g : E → F} (hg : ContDiff ℝ ∞ g) (x : E)
    (hs : Function.Surjective (fderiv ℝ g x)) :
    ∃ p : E → E, p 0 = x ∧ ContDiffAt ℝ ∞ p 0 ∧ (∀ v, fderiv ℝ p 0 v = v) ∧
      ∀ᶠ v in 𝓝 (0 : E), g (p v) = g x + fderiv ℝ g x v := by
  obtain ⟨φ,hx,hφ,hf,hi⟩ := regularNormal hg x hs
  have hf' := (hf.contDiffAt (φ.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hi' := hi.contDiffAt (φ.open_target.mem_nhds (φ.map_source hx))
  let b := fun v => φ x + fderiv ℝ φ x v
  have hb : ContDiff ℝ ∞ b := contDiff_const.add (fderiv ℝ φ x).contDiff
  have hb0 : b 0 = φ x := by simp [b]
  have hbi : ContDiffAt ℝ ∞ φ.symm (b 0) := hb0.symm ▸ hi'
  refine ⟨φ.symm ∘ b, by rw [Function.comp_apply,hb0,φ.left_inv hx],
    hbi.comp 0 hb.contDiffAt, ?_, ?_⟩
  · have hid := ((hi'.differentiableAt (by simp)).hasFDerivAt.comp x hf'.hasFDerivAt).unique
      ((hasFDerivAt_id x).congr_of_eventuallyEq
        ((φ.open_source.eventually_mem hx).mono fun _ hy => φ.left_inv hy))
    have hdb : HasFDerivAt b (fderiv ℝ φ x) 0 :=
      (fderiv ℝ φ x).hasFDerivAt.const_add (φ x)
    intro v
    rw [fderiv_comp 0 (hbi.differentiableAt (by simp)) hdb.differentiableAt, hb0,
      hdb.fderiv, hid]
    rfl
  · have hfst := hf'.hasFDerivAt.fst.unique
      ((hg.differentiable (by simp) x).hasFDerivAt.congr_of_eventuallyEq
        ((φ.open_source.eventually_mem hx).mono fun y hy => hφ y hy))
    have ht : b 0 ∈ φ.target := hb0.symm ▸ φ.map_source hx
    filter_upwards [hb.continuous.continuousAt.eventually
      (φ.open_target.eventually_mem ht)] with v hv
    have hd : (fderiv ℝ φ x v).1 = fderiv ℝ g x v := DFunLike.congr_fun hfst v
    change g (φ.symm (b v)) = _
    rw [← hφ _ (φ.map_target hv), φ.right_inv hv]
    change (φ x).1 + (fderiv ℝ φ x v).1 = _
    rw [hφ x hx, hd]

end Cutting.Degeneration.Transport

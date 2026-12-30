module

public import Cutting.Degeneration.SymplecticTransport
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Pullback of the symplectic form along transported parametrisations

A parametrisation of a fixed fibre has vertical family velocities
in every direction. We can therefore compare its pullback of the
ambient form with the pullback along the transported parametrisation.
The two maps only need to be related by transport locally.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {t : ℝ}
  {F : Ambient ι κ → Ambient ι κ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → Ambient ι κ} {x : E}

/-- Test the derivative on a line through the base point. -/
theorem familyVelocity_of_fderiv (hf : DifferentiableAt ℝ f x)
    (hm : ∀ᶠ y in 𝓝 x, f y ∈ family L) (u : E) :
    FamilyVelocity L (f x) (fderiv ℝ f x u) := by
  let c : ℝ → E := fun s => x + s • u
  have h₀ : c 0 = x := by simp [c]
  have hd : HasDerivAt c u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x)
  refine ⟨f ∘ c, congrArg f h₀, hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm, ?_⟩
  have hm' : ∀ᶠ y in 𝓝 (c 0), f y ∈ family L := by rwa [h₀]
  exact hd.continuousAt.eventually hm'

/-- Transporting any local parametrisation of a fixed parameter fibre
preserves its pulled back form, even for a parametrisation with kernel. -/
theorem SmoothTransportAt.pullback (h : SmoothTransportAt L ℓ t (f x) F)
    (hL : Function.Injective L) (hf : ContDiffAt ℝ ∞ f x)
    (he : ∀ᶠ y in 𝓝 x, g y = F (f y))
    (hm : ∀ᶠ y in 𝓝 x, f y ∈ family L)
    (hc : ∀ᶠ y in 𝓝 x, (f y).1 = (f x).1) :
    ContDiffAt ℝ ∞ g x ∧ ∀ u v : E,
      flatForm ι κ ![fderiv ℝ g x u, fderiv ℝ g x v] =
        flatForm ι κ ![fderiv ℝ f x u, fderiv ℝ f x v] := by
  have hF := h.smooth.self_of_nhds
  have he' : g =ᶠ[𝓝 x] F ∘ f := he
  refine ⟨(hF.comp x hf).congr_of_eventuallyEq he', ?_⟩
  have hd := hf.differentiableAt (by simp)
  have hv := familyVelocity_of_fderiv hd hm
  have hz (w : E) : (fderiv ℝ f x w).1 = 0 :=
    DFunLike.congr_fun (hd.hasFDerivAt.fst.unique
      ((hasFDerivAt_const (f x).1 x).congr_of_eventuallyEq hc)) w
  intro u v
  rw [he'.fderiv_eq (𝕜 := ℝ), fderiv_comp x (hF.differentiableAt (by simp)) hd]
  exact (h.symplectic hL (hv u) (hv v) (hz u) (hz v)).2.2

end Cutting.Degeneration.Transport

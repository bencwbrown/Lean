module

public import Cutting.Degeneration.FamilyVelocity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The linearised equations for arbitrary family velocities

We first lift a curve to the graph by the fixed linear decoder.
The product rule then gives both equations, even when a pair vanishes.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

section Projections

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F}

private theorem leftDeriv (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => (f t).1) v.1 0 :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt 0 h

private theorem rightDeriv (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => (f t).2) v.2 0 :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt 0 h

end Projections

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {p X : Ambient ι κ} {b : Axis κ}

theorem family_velocity_equations (hL : Function.Injective L) (hp : products p = L b)
    (hX : FamilyVelocity L p X) :
    ∃ B : Axis κ, (∀ i, X.2.1 i * p.2.2.1 i + p.2.1 i * X.2.2.1 i = L B i) ∧
      ∀ j, -X.1 * b.2 j + (1 - p.1) * B.2 j = X.1 * p.2.2.2.1 j + p.1 * X.2.2.2.1 j := by
  obtain ⟨f,hf,hdf,hm⟩ := hX
  obtain ⟨R,hR⟩ := decoder_exists hL
  let g := fun t => R (products (f t))
  let D := fun i => X.2.1 i * p.2.2.1 i + p.2.1 i * X.2.2.1 i
  have hd : HasDerivAt (fun t => products (f t)) D 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    have hz := hasDerivAt_pi.mp (leftDeriv (rightDeriv hdf)) i
    have hw := hasDerivAt_pi.mp (leftDeriv (rightDeriv (rightDeriv hdf))) i
    have h := hz.mul hw
    rw [hf] at h
    exact h
  have hg : HasDerivAt g (R D) 0 :=
    (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  refine ⟨R D, ?_, ?_⟩
  · have hl := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hg
    have e : (fun t => products (f t)) =ᶠ[𝓝 0] (L ∘ g) :=
      hm.mono fun _ ht => (recover hR ht).1
    exact congrFun (hd.unique (hl.congr_of_eventuallyEq e))
  · intro j
    have ht := leftDeriv hdf
    have hv := hasDerivAt_pi.mp (rightDeriv hg) j
    have hu := hasDerivAt_pi.mp (leftDeriv (rightDeriv (rightDeriv (rightDeriv hdf)))) j
    have h₁ := (ht.const_sub 1).mul hv
    have h₂ := ht.mul hu
    have e : (fun t => (1 - (f t).1) * (g t).2 j) =ᶠ[𝓝 0]
        (fun t => (f t).1 * (f t).2.2.2.1 j) :=
      hm.mono fun _ h => congrFun (recover hR h).2 j
    have h₀ : g 0 = b := by rw [show g 0 = R (products (f 0)) from rfl,hf,hp,hR b]
    have H := h₁.unique (h₂.congr_of_eventuallyEq e)
    rw [h₀,hf] at H
    exact H

end Cutting.Degeneration.Transport

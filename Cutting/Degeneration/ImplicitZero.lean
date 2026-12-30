module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Smoothly solving the zero equation in one factor

For the moment equation the only derivative needed is along the
positive scaling directions, with the initial coordinates held fixed.
Pairing the equation with the identity on those initial coordinates
reduces the problem to the inverse function theorem.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff

namespace Cutting.Degeneration

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

theorem smooth_zero_section (f : X × U → U) (hf : ContDiff ℝ ∞ f) (x : X)
    (hx : f (x,0) = 0)
    (hk : ∀ u : U, HasDerivAt (fun s : ℝ => f (x,s • u)) 0 0 → u = 0) :
    ∃ a : X → U, a x = 0 ∧ ContDiffAt ℝ ∞ a x ∧ ∀ᶠ y in 𝓝 x, f (y,a y) = 0 := by
  let z : X × U := (x,0)
  let g : X × U → X × U := fun p => (p.1,f p)
  have hg : ContDiffAt ℝ ∞ g z := contDiffAt_fst.prodMk hf.contDiffAt
  have he : g z = z := Prod.ext rfl hx
  have hd := (hg.differentiableAt (by simp)).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ g z) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,u⟩ hv
    have hv' := hd.fst.unique (ContinuousLinearMap.fst ℝ X U).hasFDerivAt
    have hz : v = 0 := by
      rw [← show (ContinuousLinearMap.fst ℝ X U) (v,u) = v from rfl,← hv']
      exact congrArg Prod.fst hv
    subst v
    have hh : HasDerivAt (fun s : ℝ => (x,s • u)) (0,u) 0 := by
      simpa only [one_smul] using
        (hasDerivAt_const (0 : ℝ) x).prodMk ((hasDerivAt_id' (0 : ℝ)).smul_const u)
    have hu := hd.snd.comp_hasDerivAt_of_eq 0 hh (by simp [z])
    have hu' : (fderiv ℝ g z (0,u)).2 = 0 := congrArg Prod.snd hv
    have h0 := hk u (hu.congr_deriv hu')
    exact Prod.ext rfl h0
  have := FiniteDimensional.completeSpace ℝ (X × U)
  let e : (X × U) ≃L[ℝ] (X × U) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ g z).toLinearMap hinj).toContinuousLinearEquiv
  have hd' : HasFDerivAt g (e : (X × U) →L[ℝ] (X × U)) z := hd
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let φ := hg.toOpenPartialHomeomorph g hd' hn
  have hz : z ∈ φ.target := he ▸ hg.image_mem_toOpenPartialHomeomorph_target hd' hn
  have hsymm : φ.symm z = z :=
    (congrArg φ.symm he.symm).trans (hg.localInverse_apply_image hd' hn)
  have hs : ContDiffAt ℝ ∞ φ.symm z := he ▸ hg.to_localInverse hd' hn
  let i : X → X × U := fun y => (y,0)
  have hi : ContDiffAt ℝ ∞ i x := contDiffAt_id.prodMk contDiffAt_const
  refine ⟨fun y => (φ.symm (i y)).2,congrArg Prod.snd hsymm,(hs.comp x hi).snd,?_⟩
  filter_upwards [hi.continuousAt.eventually (φ.open_target.eventually_mem hz)] with y hy
  have h : g (φ.symm (i y)) = i y := φ.right_inv hy
  have h₁ : (φ.symm (i y)).1 = y := congrArg Prod.fst h
  have h₂ : f (φ.symm (i y)) = 0 := congrArg Prod.snd h
  rw [← show ((φ.symm (i y)).1,(φ.symm (i y)).2) = φ.symm (i y) from rfl,h₁] at h₂
  exact h₂

end Cutting.Degeneration

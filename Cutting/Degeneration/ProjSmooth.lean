module

public import Cutting.Degeneration.AnalyticProj
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth plots in Proj

Test every same-degree ratio a/b near a point of D₊(b). Any
cone representatives may be used. They need not vary continuously.
Rescaling the representatives cancels from every such test.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}

variable (𝒜 : ℕ → Submodule ℂ R) [GradedAlgebra 𝒜]

def ProjSmoothAt (f : V → AnalyticProj 𝒜) (x : V) : Prop :=
  ∀ (g : V → R →ₐ[ℂ] ℂ) (hg : ∀ y, ConeNonzero 𝒜 (g y)),
    (∀ᶠ y in 𝓝 x, conePoint 𝒜 (g y) (hg y) = (f y).point) →
    ∀ m, ∀ a ∈ 𝒜 m, ∀ b ∈ 𝒜 m, g x b ≠ 0 →
      (∀ᶠ y in 𝓝 x, g y b ≠ 0) ∧ ContDiffAt ℝ ∞ (fun y => g y a / g y b) x

theorem projSmoothAt_of_eval (f : V → AnalyticProj 𝒜)
    (g : V → R →ₐ[ℂ] ℂ) (hg : ∀ y, ConeNonzero 𝒜 (g y))
    (he : ∀ᶠ y in 𝓝 x, conePoint 𝒜 (g y) (hg y) = (f y).point)
    (hs : ∀ a : R, ContDiffAt ℝ ∞ (fun y => g y a) x) : ProjSmoothAt 𝒜 f x := by
  intro k hk h m a ha b hb hne
  have eq := (h.and he).mono (fun _ hy => hy.1.trans hy.2.symm)
  have hn : g x b ≠ 0 := (conePoint_eq_iff.mp eq.self_of_nhds m b hb).not.mp hne
  have hn' := (hs b).continuousAt.eventually_ne hn
  constructor
  · filter_upwards [eq, hn'] with y hy hny
    exact (conePoint_eq_iff.mp hy m b hb).not.mpr hny
  have hs' : ContDiffAt ℝ ∞ (fun y => g y a / g y b) x := by
    simp only [div_eq_mul_inv]
    exact (hs a).mul ((hs b).inv hn)
  apply hs'.congr_of_eventuallyEq
  filter_upwards [eq] with y hy
  obtain ⟨c,hc,hh⟩ := conePoint_scale hy
  exact (congrArg₂ (· / ·) (hh m a ha) (hh m b hb)).trans (mul_div_mul_left _ _ (pow_ne_zero m hc))

end Cutting.Degeneration

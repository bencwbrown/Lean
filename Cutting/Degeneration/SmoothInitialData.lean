module

public import Cutting.Degeneration.RescaledIntegral
public import Cutting.Degeneration.SmoothComposition
public import Cutting.Degeneration.SmallStep

/-!
# Smooth dependence on the initial point, with the variational equation

We work on a fixed interval in the Banach space of continuous paths.
The map sending a path to the integral of the vector field along it is
smooth near a constant path. The implicit step solves the integral
equation for all nearby initial points with a common positive time
scale. Differentiating in the path space before evaluating at a time
gives the variational equation without interchanging partial derivatives.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E] {S : Set E} {f : E → E} {x : E}

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem implicit_paths (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (hx : x ∈ S) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : E → C(Time 1,E), ∀ᶠ y in 𝓝 x,
      (∀ t, Q y t ∈ S) ∧ ContDiffAt ℝ ∞ Q y ∧
      Q y = constPath y + c • primitive 1 E (superpose f (Q y)) := by
  let B := fun u : C(Time 1,E) => primitive 1 E (superpose f u)
  have h : ∀ᶠ u in 𝓝 (constPath x), (∀ t, u t ∈ S) ∧ ContDiffAt ℝ ∞ B u := by
    filter_upwards [superpose_eventually (u := constPath x) ho (fun _ => hx)] with u hu
    exact ⟨hu, (primitive 1 E).contDiff.contDiffAt.comp u (superpose_smooth ho hf hu)⟩
  obtain ⟨c,hc,J,hJ⟩ := smooth_small_step (P := fun u : C(Time 1,E) => ∀ t, u t ∈ S) h
  refine ⟨c, hc, J ∘ constPath, ?_⟩
  filter_upwards [constPath.continuous.continuousAt (x := x) |>.eventually hJ] with y hy
  exact ⟨hy.1, hy.2.1.comp y (constPath (E := E)).contDiff.contDiffAt, hy.2.2⟩

private theorem implicit_variation (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    {c : ℝ} {Q : E → C(Time 1,E)} {y : E}
    (hu : ∀ t, Q y t ∈ S) (hq : ContDiffAt ℝ ∞ Q y)
    (he : ∀ᶠ z in 𝓝 y, Q z = constPath z + c • primitive 1 E (superpose f (Q z))) (v : E) :
    fderiv ℝ Q y v = constPath v + c • primitive 1 E
      (fderiv ℝ (superpose f) (Q y) (fderiv ℝ Q y v)) := by
  have h := ((superpose_smooth ho hf hu).differentiableAt (by simp)).hasFDerivAt.comp y
    (hq.differentiableAt (by simp)).hasFDerivAt
  have hd := (constPath.hasFDerivAt (x := y)).add
    (((primitive 1 E).hasFDerivAt.comp y h).const_smul c)
  exact DFunLike.congr_fun (hd.congr_of_eventuallyEq (f₁ := Q) he).fderiv v

/-- A fixed-time solution map is smooth on a common neighbourhood of the
initial point. Its derivative in any direction solves the linearised ODE. -/
theorem localSmoothODE (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (hx : x ∈ S) :
    ∃ c : ℝ, 0 < c ∧ ∃ P : ℝ → E → E, ∀ᶠ y in 𝓝 x,
      P 0 y = y ∧
      (∀ t ∈ Set.Ioo (-c) c, P t y ∈ S ∧
        HasDerivAt (fun s => P s y) (f (P t y)) t ∧ ContDiffAt ℝ ∞ (P t) y) ∧
      ∀ v, fderiv ℝ (P 0) y v = v ∧ ∀ t ∈ Set.Ioo (-c) c,
        HasDerivAt (fun s => fderiv ℝ (P s) y v)
          (fderiv ℝ f (P t y) (fderiv ℝ (P t) y v)) t := by
  obtain ⟨c,hc,Q,hQ⟩ := implicit_paths ho hf hx
  let P := fun t : ℝ => (readPath c t : C(Time 1,E) →L[ℝ] E) ∘ Q
  refine ⟨c,hc,P,?_⟩
  filter_upwards [hQ.eventually_nhds] with y hy
  obtain ⟨hu,hq,he⟩ := hy.self_of_nhds
  obtain ⟨h₀,hd⟩ := rescaled_integral hc he
  refine ⟨h₀, ?_, ?_⟩
  · intro t ht
    refine ⟨hu _, ?_, (readPath c t).contDiff.contDiffAt.comp y hq⟩
    have H := hd t ht
    rw [show readPath c t (superpose f (Q y)) = f (P t y) from
      superpose_apply ho hf hu (timeProj 1 (t/c))] at H
    exact H
  intro v
  have hD : ∀ s, fderiv ℝ (P s) y v = readPath c s (fderiv ℝ Q y v) := by
    intro s
    exact DFunLike.congr_fun ((readPath c s).hasFDerivAt.comp y
      (hq.differentiableAt (by simp)).hasFDerivAt).fderiv v
  have hv := implicit_variation ho hf hu hq (hy.mono fun _ hz => hz.2.2) v
  obtain ⟨h₁,hdv⟩ := rescaled_integral hc hv
  simp only [hD]
  refine ⟨h₁, ?_⟩
  intro t ht
  have H := hdv t ht
  rw [show readPath c t (fderiv ℝ (superpose f) (Q y) (fderiv ℝ Q y v)) =
      fderiv ℝ f (P t y) (readPath c t (fderiv ℝ Q y v)) from
    superpose_fderiv_apply ho hf hu _ (timeProj 1 (t/c))] at H
  exact H

end Cutting.Degeneration.Transport

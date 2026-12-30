module

public import Cutting.Degeneration.ReductionStages
public import Cutting.Degeneration.JointPullback
public import Cutting.Degeneration.DetectForm

/-!
# Projective coordinates for the two full joint quotients

The chart of a source orbit is read by following the orbit to zero.
The smoothness test on each quotient uses smooth
local lifts to its own joint level. For a chart section at one we
reverse the flow on a section at zero.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ} {c : ι → ℂ}

open scoped Manifold

/-- Read the affine chart after projecting a smooth section of the full level. -/
def HasChartSections (P : JointOrbit L ℓ d s ≃ₜ Projectivization ℂ (V (Option κ))) : Prop :=
  ∀ i, ∃ f : (Option κ → ℂ) → levelAt L ℓ d s,
    (∀ x, ContDiffAt ℝ ∞ (fun y => (f y).val) x) ∧ ∀ x, P (jointMk (f x)) = chartPoint i x

theorem HasChartSections.reverse {P : JointOrbit L ℓ d 0 ≃ₜ Projectivization ℂ (V (Option κ))}
    (hp : HasChartSections P) (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    HasChartSections ((reducedEndpoint hL h).trans P) := by
  intro i
  obtain ⟨g,hg,he⟩ := hp i
  refine ⟨(regularEndpoint hL h).symm ∘ g, ?_, ?_⟩
  · intro x
    exact (regularTransport_pullback hL h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ g (hg x)).1
  · intro x
    rw [Function.comp_apply, ← reducedEndpoint_symm_mk, Homeomorph.trans_apply,
      Homeomorph.apply_symm_apply, he]

variable [Nonempty ι]
variable (hL : Function.Injective L) (h : RegularLevel ℓ d) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)

/-- Projective coordinates on the quotient of the full central level. -/
def centralPresentation (hL : Function.Injective L) (h : RegularLevel ℓ d) (haxis : L (1,0) = c)
    (hc : ∀ i, c i ≠ 0) :
    JointOrbit L ℓ d 0 ≃ₜ Projectivization ℂ (V (Option κ)) :=
  (stages hL h haxis).trans (centralHomeo (Option κ) h hc)

/-- On the source the same coordinates are read at the endpoint. -/
def sourcePresentation (hL : Function.Injective L) (h : RegularLevel ℓ d) (haxis : L (1,0) = c)
    (hc : ∀ i, c i ≠ 0) :
    JointOrbit L ℓ d 1 ≃ₜ Projectivization ℂ (V (Option κ)) :=
  (reducedEndpoint hL h).trans (centralPresentation hL h haxis hc)

theorem central_sections : HasChartSections (centralPresentation hL h haxis hc) := by
  intro i
  refine ⟨jointSection h haxis ∘ centralLift h hc i, fun x => ?_, fun x => ?_⟩
  · exact jointSection_smooth h haxis (g := centralLift h hc i)
      (centralLift_smooth h hc i).contDiffAt
  · rw [Function.comp_apply, centralPresentation, Homeomorph.trans_apply,
      stages_section, centralLift_projects]

theorem source_sections : HasChartSections (sourcePresentation hL h haxis hc) :=
  (central_sections hL h haxis hc).reverse hL h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem centralPresentation_smooth_iff (f : E → JointOrbit L ℓ d 0) (x : E) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Option κ → ℂ) ∞ (centralPresentation hL h haxis hc ∘ f) x ↔
      HasJointLift f x :=
  (central_smooth_iff h hc (stages hL h haxis ∘ f) x).trans (stages_lift_iff hL h haxis f x)

theorem sourcePresentation_smooth_iff (f : E → JointOrbit L ℓ d 1) (x : E) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Option κ → ℂ) ∞ (sourcePresentation hL h haxis hc ∘ f) x ↔
      HasJointLift f x :=
  (centralPresentation_smooth_iff hL h haxis hc (reducedEndpoint hL h ∘ f) x).trans
    (endpoint_lift_iff hL h f x)

/-- Any parametrisation of the original level, read in endpoint coordinates.
The equality is valid on every chart containing the projected point. -/
theorem sourcePresentation_pullback (f : E → levelAt L ℓ d 1)
    (hf : ContDiffAt ℝ ∞ (fun y => (f y).val) x) (i : Option (Option κ))
    (hi : sourcePresentation hL h haxis hc (jointMk (f x)) ∈ chartDomain i)
    (u v : E) :
    let p := fun y => (f y).val
    let w := fun y => chartCoord i (sourcePresentation hL h haxis hc (jointMk (f y)))
    flatForm ι κ ![fderiv ℝ p x u, fderiv ℝ p x v] =
      (d - realSlack ℓ) * fsChart i (w x) ![fderiv ℝ w x u, fderiv ℝ w x v] := by
  obtain ⟨hg,he⟩ := regularEndpoint_pullback hL h f hf
  exact (he u v).symm.trans
    (joint_pullback hL h haxis hc (regularEndpoint hL h ∘ f) hg i hi u v)

/-- The form on the central quotient satisfies the pullback identity
already on the full joint level, before any pair has been removed. -/
theorem central_represents :
    Represents (centralPresentation hL h haxis hc) (fun i => (d - realSlack ℓ) • fsChart i) := by
  intro f x hf i hi u v
  exact joint_pullback hL h haxis hc f hf i hi u v

end Cutting.Degeneration.Transport

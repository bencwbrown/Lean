module

public import Cutting.Degeneration.JointOrbit
public import Cutting.Degeneration.RegularPullback

/-!
# Smooth local lifts through the joint quotient

The lifted map need only represent the prescribed orbits near the
base point. Transporting a lift by either time map then gives a lift
at the other end, smooth at the same point.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth local lifting to the original ambient coordinates of the level. -/
def HasJointLift (f : E → JointOrbit L ℓ d s) (x : E) : Prop :=
  ∃ g : E → levelAt L ℓ d s, ContDiffAt ℝ ∞ (fun y => (g y).val) x ∧
    ∀ᶠ y in 𝓝 x, jointMk (g y) = f y

/-- The quotient time map identifies the two local lifting conditions. -/
theorem endpoint_lift_iff (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (f : E → JointOrbit L ℓ d 1) (x : E) :
    HasJointLift (reducedEndpoint hL h ∘ f) x ↔ HasJointLift f x := by
  constructor
  · rintro ⟨g,hg,he⟩
    refine ⟨(regularEndpoint hL h).symm ∘ g, ?_, ?_⟩
    · exact (regularTransport_pullback hL h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ g hg).1
    · filter_upwards [he] with y hy
      rw [Function.comp_apply] at hy
      rw [Function.comp_apply, ← reducedEndpoint_symm_mk, hy, Homeomorph.symm_apply_apply]
  · rintro ⟨g,hg,he⟩
    refine ⟨regularEndpoint hL h ∘ g, (regularEndpoint_pullback hL h g hg).1, ?_⟩
    filter_upwards [he] with y hy
    rw [Function.comp_apply, Function.comp_apply, ← reducedEndpoint_mk, hy]

end Cutting.Degeneration.Transport

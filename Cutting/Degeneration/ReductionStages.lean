module

public import Cutting.Degeneration.JointProjection
public import Cutting.Degeneration.JointLifts
public import Cutting.Degeneration.CentralReduction

/-!
# The full central quotient and the two successive reductions

Forgetting the pair phases descends to the quotient. The pair section
gives the inverse on orbits. Both maps are continuous for the quotient
topologies and identify the respective smooth local lifting conditions.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ} {c : ι → ℂ}

variable (hL : Function.Injective L) (h : RegularLevel ℓ d) (haxis : L (1,0) = c)

/-- Passing directly to joint orbits gives exactly the same space as
first removing the pair phases and then dividing by the last circle. -/
def stages (hL : Function.Injective L) (h : RegularLevel ℓ d) (haxis : L (1,0) = c) :
    JointOrbit L ℓ d 0 ≃ₜ Orbit (centralLevel (Option κ) ℓ c d) := by
  let F : JointOrbit L ℓ d 0 → Orbit (centralLevel (Option κ) ℓ c d) :=
    Quotient.lift (orbitMk ∘ jointForget hL h haxis)
      (fun a b hab => (orbitMk_eq _ _).mpr ((jointMk_iff_phase hL h haxis a b).mp
        ((jointMk_eq a b).mpr hab)))
  let G : Orbit (centralLevel (Option κ) ℓ c d) → JointOrbit L ℓ d 0 :=
    Quotient.lift (jointMk ∘ jointSection h haxis) (by
      intro p q hpq
      apply (jointMk_iff_phase hL h haxis _ _).mpr
      rw [jointForget_section, jointForget_section]
      exact hpq)
  refine ⟨⟨F,G,?_,?_⟩,?_,?_⟩
  · intro p
    obtain ⟨a,rfl⟩ := jointMk_surjective p
    exact jointMk_section_forget hL h haxis a
  · intro q
    induction q using Quotient.inductionOn with
    | _ p => exact congrArg orbitMk (jointForget_section hL h haxis p)
  · exact jointMk_isQuotientMap.continuous_iff.mpr
      (continuous_orbitMk.comp (continuous_jointForget hL h haxis))
  · exact isQuotientMap_quotient_mk'.continuous_iff.mpr
      (continuous_jointMk.comp (continuous_jointSection h haxis))

theorem stages_mk (a : levelAt L ℓ d 0) :
    stages hL h haxis (jointMk a) = orbitMk (jointForget hL h haxis a) := rfl

theorem stages_section (p : centralLevel (Option κ) ℓ c d) :
    stages hL h haxis (jointMk (jointSection h haxis p)) = orbitMk p := by
  rw [stages_mk, jointForget_section]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem stages_lift_iff (f : E → JointOrbit L ℓ d 0) (x : E) :
    HasLocalLift (stages hL h haxis ∘ f) x ↔ HasJointLift f x := by
  constructor
  · rintro ⟨g,hg,he⟩
    refine ⟨jointSection h haxis ∘ g, jointSection_smooth h haxis hg, ?_⟩
    filter_upwards [he] with y hy
    apply (stages hL h haxis).injective
    exact (stages_section hL h haxis _).trans hy
  · rintro ⟨g,hg,he⟩
    refine ⟨jointForget hL h haxis ∘ g, (jointCoords_smooth hL).contDiffAt.comp x hg, ?_⟩
    filter_upwards [he] with y hy
    exact (stages_mk hL h haxis _).symm.trans (congrArg (stages hL h haxis) hy)

end Cutting.Degeneration.Transport

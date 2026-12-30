module

public import Cutting.Degeneration.ProjectiveSystem
public import Cutting.Degeneration.CommonMoments

/-!
# Theorem 3.1 on each regular reduction

The point of keeping the same presentation in the descent and action
theorems is that the Hamiltonian identity then uses the unique reduced
form. It is the pullback of the scaled Fubini–Study form by the actual
endpoint. Only the auxiliary moment is read off before transport.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ} {c : ι → ℂ}

variable [Nonempty ι]
variable (hL : Function.Injective L) (h : RegularLevel ℓ d) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)

def reducedAction : (Option κ → Circle) → JointOrbit L ℓ d 1 → JointOrbit L ℓ d 1 :=
  modelAction (sourcePresentation hL h haxis hc)

def reducedMoments : JointOrbit L ℓ d 1 → Option κ → ℝ :=
  modelMoment (sourcePresentation hL h haxis hc) (d - realSlack ℓ)

/-- Here `none` labels h and `some j` labels the transverse moments.
The omitted barycentric coordinate is the moment of the radial axis. -/
theorem reducedMoments_range :
    Set.range (reducedMoments hL h haxis hc) =
      {m | 0 ≤ m none ∧ (∀ j, 0 ≤ m (some j)) ∧
        m none + ∑ j, m (some j) ≤ d - realSlack ℓ} := by
  rw [reducedMoments, modelMoment_range _ (sub_pos.mpr h.1)]
  ext m
  simp only [momentSimplex, Set.mem_ofPred_eq, Fintype.sum_option]
  constructor
  · rintro ⟨hn,hs⟩
    exact ⟨hn none, fun j => hn (some j), hs⟩
  · rintro ⟨hy,hu,hs⟩
    exact ⟨fun j => by cases j with
      | none => exact hy
      | some k => exact hu k, hs⟩

/-- The toric system in the central presentation of the joint orbit space. -/
theorem centralToricSystem :
    ToricSystem (centralPresentation hL h haxis hc) (d - realSlack ℓ)
      (modelAction (centralPresentation hL h haxis hc))
      (modelMoment (centralPresentation hL h haxis hc) (d - realSlack ℓ)) :=
  model_toric _ (sub_pos.mpr h.1)

theorem reducedAction_conjugate (g : Option κ → Circle) (a : JointOrbit L ℓ d 1) :
    reducedEndpoint hL h (reducedAction hL h haxis hc g a) =
      modelAction (centralPresentation hL h haxis hc) g (reducedEndpoint hL h a) := by
  apply (centralPresentation hL h haxis hc).injective
  exact (modelAction_apply (sourcePresentation hL h haxis hc) g a).trans
    (modelAction_apply (centralPresentation hL h haxis hc) g (reducedEndpoint hL h a)).symm

/-- All the identifications refer to the same action, reduced form
and map on the regular locus, for every point of the reduction. -/
structure RegularIntegrable : Prop where
  descent : SymplecticDescent (reducedEndpoint hL h) (centralPresentation hL h haxis hc)
    (d - realSlack ℓ)
  toric : ToricSystem (sourcePresentation hL h haxis hc) (d - realSlack ℓ)
    (reducedAction hL h haxis hc) (reducedMoments hL h haxis hc)
  auxiliary : ∀ ζ a, reducedAction hL h haxis hc (factor none ζ) (jointMk a) =
    jointMk (auxiliaryTurn ζ a)
  first : ∀ a, reducedMoments hL h haxis hc (jointMk a) none = coordMoment a.val.2.2.2.2
  transverse : ∀ a j, reducedMoments hL h haxis hc (jointMk a) (some j) =
    coordMoment ((regularEndpoint hL h a).val.2.2.2.1 j)
  restriction : ∀ a, commonMoments hL d (includeLevel h a) =
    (ℓ, reducedMoments hL h haxis hc (jointMk a))

theorem regularIntegrableSystem : RegularIntegrable hL h haxis hc where
  descent := regularReducedTransport hL h haxis hc
  toric := model_toric _ (sub_pos.mpr h.1)
  auxiliary := source_action_aux hL h haxis hc
  first := source_moment_aux hL h haxis hc
  transverse a j := congrFun (source_moment_project hL h haxis hc a) (some j)
  restriction := commonMoments_restriction hL h haxis hc

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.PhaseGeometry
public import Cutting.Degeneration.ReducedTransport

/-!
# The reduced torus and its moments in the original variables

The projective action has a concrete lift at zero. It changes y and U
independently, leaving the pairs untouched. On the original level
only the y factor is read directly. The other moments are read after
following the actual gradient–Hamiltonian endpoint.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ} {c : ι → ℂ}

/-- Order the auxiliary coordinate first, then the transverse coordinates. -/
def tailMoment (a : Ambient ι κ) : Option κ → ℝ
  | none => coordMoment a.2.2.2.2
  | some j => coordMoment (a.2.2.2.1 j)

theorem tailMoment_smooth (ι κ : Type*) [Fintype ι] [Fintype κ] :
    ContDiff ℝ ∞ (tailMoment (ι := ι) (κ := κ)) := by
  refine contDiff_pi.mpr ?_
  intro j
  cases j with
  | none => exact coordMoment_contDiff.comp contDiff_snd.snd.snd.snd
  | some j =>
    exact coordMoment_contDiff.comp (contDiff_pi.mp
      (show ContDiff ℝ ∞ (fun a : Ambient ι κ => a.2.2.2.1) from contDiff_snd.snd.snd.fst) j)

def centralTurn (g : Option κ → Circle) (a : levelAt L ℓ d 0) : levelAt L ℓ d 0 := by
  let b : Ambient ι κ := (a.val.1, a.val.2.1, a.val.2.2.1,
    fun j => (g (some j) : ℂ) * a.val.2.2.2.1 j, (g none : ℂ) * a.val.2.2.2.2)
  have ht : a.val.1 = 0 := a.property.2.trans Complex.ofReal_zero
  refine ⟨b,?_⟩
  obtain ⟨v,hp,hv⟩ := a.property.1.1
  refine ⟨⟨⟨v,hp,?_⟩, a.property.1.2.1, ?_⟩, a.property.2⟩
  · simp only [ht, zero_smul] at hv
    simp only [b, ht, zero_smul]
    exact hv
  · have hm (γ : Circle) (z : ℂ) : coordMoment ((γ : ℂ) * z) = coordMoment z := by
      rw [coordMoment, map_mul, Circle.normSq_coe, one_mul, coordMoment]
    simp only [amount, b, hm]
    exact a.property.1.2.2

/-- The auxiliary circle on any level of the family. -/
def auxiliaryTurn (ζ : Circle) (a : levelAt L ℓ d s) : levelAt L ℓ d s :=
  rotateLevel (r := fun _ => 1) (c := 1) (e := ζ) (fun _ => map_one _) (map_one _)
    (Circle.normSq_coe ζ) a

theorem centralTurn_aux (ζ : Circle) (a : levelAt L ℓ d 0) :
    centralTurn (factor none ζ) a = auxiliaryTurn ζ a := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
    (Prod.ext (funext fun j => ?_) ?_)))
  · exact (one_mul _).symm
  · change a.val.2.2.1 i = 1 / 1 * a.val.2.2.1 i
    rw [div_one, one_mul]
  · change (factor (none : Option κ) ζ (some j) : ℂ) * a.val.2.2.2.1 j =
      (1 : ℂ) * a.val.2.2.2.1 j
    simp [factor]
  · change (factor (none : Option κ) ζ none : ℂ) * a.val.2.2.2.2 = (ζ : ℂ) * a.val.2.2.2.2
    simp [factor]

variable [Nonempty ι]
variable (hL : Function.Injective L) (h : RegularLevel ℓ d) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)

theorem central_turn_project (g : Option κ → Circle) (a : levelAt L ℓ d 0) :
    centralPresentation hL h haxis hc (jointMk (centralTurn g a)) =
      toricRotate g (centralPresentation hL h haxis hc (jointMk a)) := by
  simp only [centralPresentation, Homeomorph.trans_apply, stages_mk, centralHomeo_mk]
  let z := levelHomeo (Option κ) h hc (jointForget hL h haxis a)
  refine Eq.trans ?_ (toricRotate_mk g z.val (level_ne_zero (sub_pos.mpr h.1) z)).symm
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨1, ?_⟩
  rw [one_smul]
  refine Prod.ext rfl (funext fun j => ?_)
  cases j <;> rfl

theorem central_moment_project (a : levelAt L ℓ d 0) :
    modelMoment (centralPresentation hL h haxis hc) (d - realSlack ℓ) (jointMk a) =
      tailMoment a.val := by
  funext j
  let z := levelHomeo (Option κ) h hc (jointForget hL h haxis a)
  rw [modelMoment, centralPresentation, Homeomorph.trans_apply, stages_mk, centralHomeo_mk]
  refine Eq.trans (toricMoment_level _ z.val (level_ne_zero (sub_pos.mpr h.1) z) z.property j) ?_
  cases j <;> rfl

/-- The map on the quotient is exactly conjugation by the reduced endpoint. -/
theorem source_action_project (g : Option κ → Circle) (a : levelAt L ℓ d 1) :
    modelAction (sourcePresentation hL h haxis hc) g (jointMk a) =
      jointMk ((regularEndpoint hL h).symm (centralTurn g (regularEndpoint hL h a))) := by
  apply (sourcePresentation hL h haxis hc).injective
  rw [modelAction_apply, sourcePresentation, Homeomorph.trans_apply,
    Homeomorph.trans_apply, reducedEndpoint_mk, ← reducedEndpoint_symm_mk,
    Homeomorph.apply_symm_apply, central_turn_project]

theorem source_moment_project (a : levelAt L ℓ d 1) :
    modelMoment (sourcePresentation hL h haxis hc) (d - realSlack ℓ) (jointMk a) =
      tailMoment (regularEndpoint hL h a).val :=
  central_moment_project hL h haxis hc (regularEndpoint hL h a)

/-- The first factor is literally the original y rotation. -/
theorem source_action_aux (ζ : Circle) (a : levelAt L ℓ d 1) :
    modelAction (sourcePresentation hL h haxis hc) (factor none ζ) (jointMk a) =
      jointMk (auxiliaryTurn ζ a) := by
  have he : regularEndpoint hL h (auxiliaryTurn ζ a) =
      auxiliaryTurn ζ (regularEndpoint hL h a) :=
    regularTransport_rotate hL h ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
      (r := fun _ => 1) (c := 1) (e := ζ) (fun _ => map_one _) (map_one _)
      (Circle.normSq_coe ζ) a
  rw [source_action_project, centralTurn_aux, ← he, Homeomorph.symm_apply_apply]

theorem source_moment_aux (a : levelAt L ℓ d 1) :
    modelMoment (sourcePresentation hL h haxis hc) (d - realSlack ℓ) (jointMk a) none =
      coordMoment a.val.2.2.2.2 := by
  rw [source_moment_project]
  exact regularTransport_aux hL h ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ a

end Cutting.Degeneration.Transport

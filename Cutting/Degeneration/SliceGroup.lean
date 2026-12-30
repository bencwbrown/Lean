module

public import Cutting.Degeneration.SliceQuotient

/-!
# The finite group in slice coordinates

Conjugating the action by the slice parametrisation gives smooth maps
on the open coordinate domain. Every ambient stabiliser element at a
lifted point returns the slice to itself at that point, so the local
stabiliser recovers the full ambient one, including any ineffective kernel.
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace Cutting.Degeneration.Transport.FiniteSlice

variable {E A G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CommGroup G] [TopologicalSpace G] {R : SliceAction E A G}
  {Z : Set E} {p : Z} {m : ℕ} (C : FiniteSlice R Z p m)

set_option backward.isDefEq.respectTransparency.types false

/-- Parametrisation of the embedded slice by the open coordinate domain. -/
def coordChart : C.coords.D ≃ₜ C.P where
  toFun z := ⟨C.coords.lift z.val,C.coords.back z.property⟩
  invFun x := ⟨C.coords.read x.val,C.coords.forward x.property⟩
  left_inv z := Subtype.ext (C.coords.right z.property)
  right_inv x := Subtype.ext (C.coords.left x.property)
  continuous_toFun := by
    have h : ContinuousOn C.coords.lift C.coords.D :=
      fun z hz => (C.coords.lift_smooth z hz).continuousAt.continuousWithinAt
    exact (continuousOn_iff_continuous_domRestrict.mp h).subtype_mk _
  continuous_invFun := by
    have h : ContinuousOn C.coords.read C.P :=
      fun x hx => (C.coords.smooth x hx).continuousAt.continuousWithinAt
    exact (continuousOn_iff_continuous_domRestrict.mp h).subtype_mk _

/-- Ambient formula for the coordinate change induced by a group element. -/
def coordTurn (k : R.stabiliser p.val) (z : Fin m → ℝ) :=
  C.coords.read (R.act k.val (C.coords.lift z))

theorem coordTurn_maps (k : R.stabiliser p.val) :
    MapsTo (C.coordTurn k) C.coords.D C.coords.D :=
  fun _ hz => C.coords.forward (C.invariant _ k.property (C.coords.back hz))

theorem coordTurn_smooth (k : R.stabiliser p.val) (z : Fin m → ℝ) (hz : z ∈ C.coords.D) :
    ContDiffAt ℝ ∞ (C.coordTurn k) z :=
  (C.coords.smooth _ (C.invariant _ k.property (C.coords.back hz))).comp z
    ((R.act k.val).contDiff.contDiffAt.comp z (C.coords.lift_smooth z hz))

/-- Action restricted to the open uniformising domain. -/
def coordAct (k : R.stabiliser p.val) (z : C.coords.D) : C.coords.D :=
  ⟨C.coordTurn k z.val,C.coordTurn_maps k z.property⟩

theorem coordChart_act (k : R.stabiliser p.val) (z : C.coords.D) :
    C.coordChart (C.coordAct k z) = C.turn k (C.coordChart z) :=
  Subtype.ext (C.coords.left (C.invariant _ k.property (C.coords.back z.property)))

theorem coordAct_one (z : C.coords.D) : C.coordAct 1 z = z := by
  apply C.coordChart.injective
  rw [C.coordChart_act,C.turn_one]

theorem coordAct_mul (k l : R.stabiliser p.val) (z : C.coords.D) :
    C.coordAct (k*l) z = C.coordAct k (C.coordAct l z) := by
  apply C.coordChart.injective
  rw [C.coordChart_act,C.turn_mul,C.coordChart_act,C.coordChart_act]

theorem coordAct_inv (k : R.stabiliser p.val) (z : C.coords.D) :
    C.coordAct k⁻¹ (C.coordAct k z) = z := by
  rw [← C.coordAct_mul,inv_mul_cancel,C.coordAct_one]

def coordStabiliser (z : C.coords.D) : Subgroup (R.stabiliser p.val) where
  carrier := {k | C.coordAct k z = z}
  one_mem' := C.coordAct_one z
  mul_mem' := by
    intro k l hk hl
    exact (C.coordAct_mul k l z).trans ((congrArg (C.coordAct k) hl).trans hk)
  inv_mem' := by
    intro k hk
    exact (congrArg (C.coordAct k⁻¹) (Eq.symm hk)).trans (C.coordAct_inv k z)

theorem mem_coordStabiliser (z : C.coords.D) (k : R.stabiliser p.val) :
    k ∈ C.coordStabiliser z ↔ k.val ∈ R.stabiliser (C.coords.lift z.val) := by
  change C.coordAct k z = z ↔ _
  rw [← C.coordChart.injective.eq_iff,C.coordChart_act,Subtype.ext_iff]
  rfl

theorem stabiliser_le (z : C.coords.D) :
    R.stabiliser (C.coords.lift z.val) ≤ R.stabiliser p.val := by
  intro g hg
  change R.act g (C.coords.lift z.val) = C.coords.lift z.val at hg
  exact C.returns _ (C.coords.back z.property) g (hg.symm ▸ C.coords.back z.property)

/-- The natural inclusion of the chart group in the ambient group
identifies the two stabilisers at every point of the chart. -/
def coordStabiliserEquiv (z : C.coords.D) :
    C.coordStabiliser z ≃* R.stabiliser (C.coords.lift z.val) where
  toFun k := ⟨k.val.val,(C.mem_coordStabiliser z k.val).mp k.property⟩
  invFun g := ⟨⟨g.val,C.stabiliser_le z g.property⟩,(C.mem_coordStabiliser z _).mpr g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end Cutting.Degeneration.Transport.FiniteSlice

module

public import Cutting.Degeneration.FiniteSlice
public import Cutting.Degeneration.StageOrbits
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Quotient

/-!
# A slice modulo its finite group is an open part of the global quotient

The angular correction maps an entire relative neighbourhood in the
level into the slice. Its continuity and the fact that it fixes the slice
show that a relatively open piece of the slice projects to an open set.
The return property then identifies the fibres of this projection.
-/

@[expose] public noncomputable section

open Filter Topology Set

namespace Cutting.Degeneration.Transport.FiniteSlice

variable {E A G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CommGroup G] [TopologicalSpace G] {R : SliceAction E A G}
  {Z : Set E} {p : Z} {m : ℕ} (C : FiniteSlice R Z p m)
  {Q : Type} {π : Z → Q}

set_option backward.isDefEq.respectTransparency.types false

/-- Action of the centre's finite stabiliser on the slice. -/
def turn (k : R.stabiliser p.val) (x : C.P) : C.P :=
  ⟨R.act k.val x.val,C.invariant _ k.property x.property⟩

theorem turn_one (x : C.P) : C.turn 1 x = x :=
  Subtype.ext (R.one x.val)

theorem turn_mul (k l : R.stabiliser p.val) (x : C.P) :
    C.turn (k*l) x = C.turn k (C.turn l x) :=
  Subtype.ext (R.mul k.val l.val x.val)

theorem turn_continuous (k : R.stabiliser p.val) : Continuous (C.turn k) :=
  ((R.act k.val).continuous.comp continuous_subtypeVal).subtype_mk _

abbrev Orbit := Quotient (stageOrbitSetoid C.turn C.turn_one C.turn_mul)

def mkOrbit (x : C.P) : C.Orbit := Quotient.mk _ x

def proj (π : Z → Q) (x : C.P) : Q := π ⟨x.val,C.level x.property⟩

def patch (π : Z → Q) : Set Q := range (C.proj π)

theorem center_mem (π : Z → Q) : π p ∈ C.patch π :=
  ⟨⟨p.val,C.center⟩,rfl⟩

theorem proj_eq (he : ∀ x y, π x = π y ↔ ∃ g, R.act g x.val = y.val)
    (x y : C.P) :
    C.proj π x = C.proj π y ↔ ∃ k : R.stabiliser p.val, R.act k.val x.val = y.val := by
  unfold proj
  rw [he]
  constructor
  · rintro ⟨g,hg⟩
    change R.act g x.val = y.val at hg
    exact ⟨⟨g,C.returns x.val x.property g (hg.symm ▸ y.property)⟩,hg⟩
  · rintro ⟨k,hk⟩
    exact ⟨k.val,hk⟩

variable [TopologicalSpace Q]

/-- Any neighbourhood in the slice projects to a neighbourhood in the
whole quotient. No ambient openness of the slice is required. -/
theorem proj_open (ho : IsOpenQuotientMap π)
    (he : ∀ x y, π x = π y ↔ ∃ g, R.act g x.val = y.val) :
    IsOpenMap (C.proj π) := by
  intro U hU
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let z : Z := ⟨x.val,C.level x.property⟩
  apply ho.isOpenMap.nhds_le z
  have hv : V ∈ 𝓝 (C.normalise x.val) := by
    rw [C.fixes x.property]
    exact hV.mem_nhds hx
  have hn := (C.normalise_smooth x.property).continuousAt.eventually
    (show ∀ᶠ y in 𝓝 (C.normalise x.val), y ∈ V from hv)
  have hval : Tendsto (Subtype.val : Z → E) (𝓝 z) (𝓝 x.val) :=
    continuous_subtypeVal.continuousAt
  change ∀ᶠ y in 𝓝 z, π y ∈ C.proj π '' _
  filter_upwards [hval.eventually hn,hval.eventually (C.correct x.val x.property)] with y hy hP
  exact ⟨⟨C.normalise y.val,hP y.property⟩,hy,
    ((he y _).mpr ⟨R.exp (C.angle y.val),rfl⟩).symm⟩

/-- Local topological quotient data for the given embedded slice.
The final identification sends each orbit to its actual image. -/
structure QuotientModel (π : Z → Q) : Prop where
  continuous : Continuous (C.proj π)
  isOpenMap : IsOpenMap (C.proj π)
  isOpen : IsOpen (C.patch π)
  center : π p ∈ C.patch π
  fibres : ∀ x y : C.P,
    C.proj π x = C.proj π y ↔ ∃ k : R.stabiliser p.val, R.act k.val x.val = y.val
  quotient : IsOpenQuotientMap (rangeFactorization (C.proj π))
  homeo : ∃ e : C.Orbit ≃ₜ C.patch π, ∀ x : C.P, (e (C.mkOrbit x)).val = C.proj π x

theorem quotientModel (ho : IsOpenQuotientMap π)
    (he : ∀ x y, π x = π y ↔ ∃ g, R.act g x.val = y.val) :
    C.QuotientModel π := by
  have hc : Continuous (C.proj π) :=
    ho.continuous.comp (continuous_subtypeVal.subtype_mk _)
  have hop := C.proj_open ho he
  have hq : IsOpenQuotientMap (rangeFactorization (C.proj π)) :=
    ⟨rangeFactorization_surjective,hc.rangeFactorization,
      hop.codRestrict (fun x => mem_range_self x)⟩
  refine ⟨hc,hop,hop.isOpen_range,C.center_mem π,C.proj_eq he,hq,?_⟩
  let e : C.Orbit ≃ₜ Quotient (Setoid.ker (rangeFactorization (C.proj π))) :=
    Homeomorph.Quotient.congrRight (by
      intro x y
      change (∃ k, C.turn k x = y) ↔
        rangeFactorization (C.proj π) x = rangeFactorization (C.proj π) y
      rw [Subtype.ext_iff]
      change _ ↔ C.proj π x = C.proj π y
      rw [C.proj_eq he]
      exact exists_congr fun _ => Subtype.ext_iff)
  let e' : Quotient (Setoid.ker (rangeFactorization (C.proj π))) ≃ₜ C.patch π :=
    IsQuotientMap.homeomorph (f := (⟨rangeFactorization (C.proj π),
      hq.continuous⟩ : ContinuousMap C.P (C.patch π))) hq.isQuotientMap
  refine ⟨e.trans e',?_⟩
  intro x
  rfl

end Cutting.Degeneration.Transport.FiniteSlice

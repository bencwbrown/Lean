module

public import Cutting.Degeneration.SliceTransition
public import Cutting.Degeneration.SliceGroup
public import Cutting.Degeneration.SlicePlots
public import Cutting.Degeneration.SliceExistence

/-!
# A smooth orbifold presented by compact orbits

We keep the actual finite groups, including any ineffective kernel.
The projection of each uniformising slice is an open neighbourhood
homeomorphic to the slice modulo its stabiliser. Transitions through
any pair of lifts are smooth inverse germs. The choice of a group
element matters, so composition is stated for specified arrows.
-/

@[expose] public noncomputable section

open Filter Topology Set TopologicalSpace
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E A G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CommGroup G] [TopologicalSpace G]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {R : SliceAction E A G} {Z : Set E} {p q : Z} {m : ℕ}

variable {Q : Type} [TopologicalSpace Q] {π : Z → Q}

structure SliceOrbifold (R : SliceAction E A G) (Z : Set E) (π : Z → Q) (m : ℕ) where
  hausdorff : T2Space Q
  countable : SecondCountableTopology Q
  openQuotient : IsOpenQuotientMap π
  invariant : ∀ g, MapsTo (R.act g) Z Z
  orbits : ∀ x y, π x = π y ↔ ∃ g, R.act g x.val = y.val
  chart : ∀ p : Z, FiniteSlice R Z p m
  model : ∀ p, (chart p).QuotientModel π

def sliceOrbifold (R : SliceAction E A G) (Z : Set E) (π : Z → Q) (m : ℕ)
    (ht : T2Space Q ∧ SecondCountableTopology Q)
    (ho : IsOpenQuotientMap π) (hinv : ∀ g, MapsTo (R.act g) Z Z)
    (he : ∀ x y, π x = π y ↔ ∃ g, R.act g x.val = y.val)
    (hc : ∀ p : Z, Nonempty (FiniteSlice R Z p m)) :
    SliceOrbifold R Z π m :=
  ⟨ht.1,ht.2,ho,hinv,he,fun p => (hc p).some,fun p => (hc p).some.quotientModel ho he⟩

namespace SliceOrbifold

variable (B : SliceOrbifold R Z π m)

theorem cover (y : Q) : ∃ p : Z, y ∈ (B.chart p).patch π := by
  obtain ⟨p,rfl⟩ := B.openQuotient.surjective y
  exact ⟨p,(B.model p).center⟩

/-- Overlap is tested at any two lifts of the same quotient point. -/
theorem overlap (z : (B.chart p).coords.D) (w : (B.chart q).coords.D) :
    (B.chart p).coordProj π z = (B.chart q).coordProj π w ↔
      ∃ g, R.act g ((B.chart p).coords.lift z.val) = (B.chart q).coords.lift w.val :=
  B.orbits _ _

variable [IsTopologicalGroup G] [T2Space G]

/-- The two inverse germs cover the identity on the quotient, including
when the chart projection has more than one sheet. -/
theorem transition (z : (B.chart p).coords.D) (w : (B.chart q).coords.D)
    (he : (B.chart p).coordProj π z = (B.chart q).coordProj π w) :
    let C := B.chart p
    let D := B.chart q
    ∃ g : G,
      let f := C.changeCoord D g
      let k := D.changeCoord C g⁻¹
      f z.val = w.val ∧ k w.val = z.val ∧
      ContDiffAt ℝ ∞ f z.val ∧ ContDiffAt ℝ ∞ k w.val ∧
      k ∘ f =ᶠ[𝓝 z.val] id ∧ f ∘ k =ᶠ[𝓝 w.val] id ∧
      (∀ᶠ t in 𝓝 z.val, ∃ ht : t ∈ C.coords.D, ∃ hf : f t ∈ D.coords.D,
        C.coordProj π ⟨t,ht⟩ = D.coordProj π ⟨f t,hf⟩) ∧
      (∀ᶠ t in 𝓝 w.val, ∃ ht : t ∈ D.coords.D, ∃ hk : k t ∈ C.coords.D,
        D.coordProj π ⟨t,ht⟩ = C.coordProj π ⟨k t,hk⟩) := by
  intro C D
  obtain ⟨g,hg⟩ := (B.overlap z w).mp he
  have hi : R.act g⁻¹ (D.coords.lift w.val) = C.coords.lift z.val := by
    change R.act g (C.coords.lift z.val) = D.coords.lift w.val at hg
    rw [← hg,← R.mul,inv_mul_cancel,R.one]
  refine ⟨g,C.changeCoord_at D g w.property hg,D.changeCoord_at C g⁻¹ z.property hi,
    C.changeCoord_smooth D g z.property w.property hg,
    D.changeCoord_smooth C g⁻¹ w.property z.property hi,
    C.changeCoord_inv D g B.invariant z.property w.property hg,?_,?_,?_⟩
  · simpa only [inv_inv] using D.changeCoord_inv C g⁻¹ B.invariant w.property z.property hi
  · filter_upwards [C.coords.openD.eventually_mem z.property,
      C.changeCoord_lifts D g B.invariant z.property w.property hg] with t ht h
    exact ⟨ht,h.1,(B.orbits _ _).mpr ⟨_,h.2⟩⟩
  filter_upwards [D.coords.openD.eventually_mem w.property,
    D.changeCoord_lifts C g⁻¹ B.invariant w.property z.property hi] with t ht h
  exact ⟨ht,h.1,(B.orbits _ _).mpr ⟨_,h.2⟩⟩

end SliceOrbifold

end Cutting.Degeneration.Transport

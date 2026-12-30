module

public import Cutting.Degeneration.SliceQuotient
public import Cutting.Degeneration.StageLifts

/-!
# Smooth plots through a prescribed point of a slice

A smooth level lift can start at any representative of the orbit.
A constant group element moves that point to the chosen one in the
slice. The smooth angular correction then brings nearby points into
the same slice without changing their projections.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport.FiniteSlice

variable {E A G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CommGroup G] [TopologicalSpace G] {R : SliceAction E A G}
  {Z : Set E} {p : Z} {m : ℕ} (C : FiniteSlice R Z p m)
  {Q : Type} {π : Z → Q}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option backward.isDefEq.respectTransparency.types false

/-- Project from the open coordinate domain into the whole quotient. -/
def coordProj (π : Z → Q) (z : C.coords.D) : Q :=
  C.proj π ⟨C.coords.lift z.val,C.coords.back z.property⟩

theorem coordProj_read (π : Z → Q) (x : C.P) :
    C.coordProj π ⟨C.coords.read x.val,C.coords.forward x.property⟩ = C.proj π x :=
  congrArg (C.proj π) (Subtype.ext (C.coords.left x.property))

theorem coordProj_range (π : Z → Q) : range (C.coordProj π) = C.patch π := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨⟨C.coords.lift z.val,C.coords.back z.property⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨⟨C.coords.read x.val,C.coords.forward x.property⟩,C.coordProj_read π x⟩

theorem coordLift_to_level (f : V → Q) (s : V) (v : V → C.coords.D)
    (hv : ContDiffAt ℝ ∞ (fun y => (v y).val) s)
    (hproj : ∀ᶠ y in 𝓝 s, C.coordProj π (v y) = f y) :
    ∃ u : V → Z, ContDiffAt ℝ ∞ (fun y => (u y).val) s ∧
      ∀ᶠ y in 𝓝 s, π (u y) = f y := by
  have h := (C.coords.lift_smooth _ (v s).property).comp s hv
  exact ⟨fun y => ⟨C.coords.lift (v y).val,C.level (C.coords.back (v y).property)⟩,h,hproj⟩

/-- The coordinate lift may be prescribed at the base point even
when the orbit has nontrivial isotropy. -/
theorem liftAt_iff_at (hinv : ∀ g, MapsTo (R.act g) Z Z)
    (he : ∀ x y, π x = π y ↔ ∃ g, R.act g x.val = y.val)
    (f : V → Q) (s : V) (x : C.P) (hx : C.proj π x = f s) :
    (∃ u : V → Z, ContDiffAt ℝ ∞ (fun y => (u y).val) s ∧
      ∀ᶠ y in 𝓝 s, π (u y) = f y) ↔
    ∃ v : V → C.coords.D, (v s).val = C.coords.read x.val ∧
      ContDiffAt ℝ ∞ (fun y => (v y).val) s ∧
      ∀ᶠ y in 𝓝 s, C.coordProj π (v y) = f y := by
  classical
  constructor
  swap
  · rintro ⟨v,_,hv,hproj⟩
    exact C.coordLift_to_level f s v hv hproj
  rintro ⟨u,hu,hproj⟩
  obtain ⟨g,hg⟩ := (he (u s) ⟨x.val,C.level x.property⟩).mp
    (hproj.self_of_nhds.trans hx.symm)
  let a (y : V) := R.act g (u y).val
  have ha : ContDiffAt ℝ ∞ a s := (R.act g).contDiff.contDiffAt.comp s hu
  have ha' : a s = x.val := hg
  have hP : a s ∈ C.P := ha'.symm ▸ x.property
  let b := C.normalise ∘ a
  have hb : ContDiffAt ℝ ∞ b s := (C.normalise_smooth hP).comp s ha
  have hb' : b s = x.val := (C.fixes hP).trans ha'
  have hm : ∀ᶠ y in 𝓝 s, b y ∈ C.P := by
    filter_upwards [ha.continuousAt.eventually (C.correct _ hP)] with y hy
    exact hy (hinv g (u y).property)
  let t (y : V) : C.P := if h : b y ∈ C.P then ⟨b y,h⟩ else x
  have ht : (fun y => (t y).val) =ᶠ[𝓝 s] b := by
    filter_upwards [hm] with y hy
    simp only [t,dite_eq_left hy]
  have hs : (t s).val = x.val := ht.self_of_nhds.trans hb'
  have hv := (C.coords.smooth _ (t s).property).comp s (hb.congr_of_eventuallyEq ht)
  refine ⟨fun y => ⟨C.coords.read (t y).val,C.coords.forward (t y).property⟩,
    congrArg C.coords.read hs,hv,?_⟩
  filter_upwards [ht,hproj] with y hy hy'
  rw [C.coordProj_read π (t y),← hy']
  symm
  apply (he (u y) ⟨(t y).val,C.level (t y).property⟩).mpr
  exact ⟨R.exp (C.angle (a y)) * g,(R.mul _ _ _).trans hy.symm⟩

theorem liftAt_iff (hinv : ∀ g, MapsTo (R.act g) Z Z)
    (he : ∀ x y, π x = π y ↔ ∃ g, R.act g x.val = y.val)
    (f : V → Q) (s : V) (hs : f s ∈ C.patch π) :
    (∃ u : V → Z, ContDiffAt ℝ ∞ (fun y => (u y).val) s ∧
      ∀ᶠ y in 𝓝 s, π (u y) = f y) ↔
    ∃ v : V → C.coords.D, ContDiffAt ℝ ∞ (fun y => (v y).val) s ∧
      ∀ᶠ y in 𝓝 s, C.coordProj π (v y) = f y := by
  obtain ⟨x,hx⟩ := hs
  constructor
  · intro h
    obtain ⟨v,_,hv,hproj⟩ := (C.liftAt_iff_at hinv he f s x hx).mp h
    exact ⟨v,hv,hproj⟩
  · rintro ⟨v,hv,hproj⟩
    exact C.coordLift_to_level f s v hv hproj

/-- The same criterion on any specified part of the quotient. -/
theorem orbitLift_iff (hinv : ∀ g, MapsTo (R.act g) Z Z)
    (he : ∀ x y, π x = π y ↔ ∃ g, R.act g x.val = y.val)
    {B : Set Q} (f : V → B) (s : V) (hs : (f s).val ∈ C.patch π) :
    HasOrbitLift π f s ↔ HasOrbitLift (C.coordProj π) f s :=
  C.liftAt_iff hinv he (fun y => (f y).val) s hs

end Cutting.Degeneration.Transport.FiniteSlice

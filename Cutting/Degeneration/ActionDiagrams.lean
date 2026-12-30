module

public import Cutting.Degeneration.SchemeAction

/-!
# The action diagrams on fibre products

Specialise the laws for W-valued points to the universal tuples on X
and T × (T × X). These equations involve only morphisms of schemes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration.DenseTorusAction

variable {X : Scheme.{0}} {K Λ : Type} [CommRing K] [AddCommGroup Λ]
  {π : X ⟶ Spec (CommRingCat.of K)} (a : DenseTorusAction π Λ)

/-- The composite X → T × X → X at the unit is the identity. -/
theorem unit_diagram :
    pullback.lift (π ≫ torusOne K Λ) (𝟙 X)
      (show _ = 𝟙 X ≫ π by rw [Category.assoc, torusOne_over, Category.comp_id,
        Category.id_comp]) ≫ a.act = 𝟙 X := by
  simpa only [TorusOperation.onPoint, Category.id_comp] using a.identity (𝟙 X)

/-- On T × (T × X), multiplying the first two factors before acting
agrees with acting first by the second factor and then by the first. -/
theorem associativity_diagram :
    let b := torusBase K Λ
    let q := pullback.snd b π ≫ π
    let t := pullback.fst b q
    let w := pullback.snd b q
    let u := w ≫ pullback.fst b π
    let x := w ≫ pullback.snd b π
    let h : t ≫ b = u ≫ b := by
      rw [Category.assoc, pullback.condition (f := b) (g := π)]
      exact pullback.condition
    let k : u ≫ b = x ≫ π := by
      rw [Category.assoc, Category.assoc, pullback.condition (f := b) (g := π)]
    pullback.lift (pullback.lift t u h ≫ torusMul K Λ) x
        (show _ = x ≫ π by rw [Category.assoc, torusMul_over, pullback.lift_fst_assoc, h, k]) ≫
      a.act =
    pullback.lift t (w ≫ a.act) (show _ = (w ≫ a.act) ≫ π by
      rw [Category.assoc, a.over]; exact pullback.condition) ≫ a.act := by
  intro b q t w u x h k
  have hw : pullback.lift u x k = w := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd]
  have e := a.assoc t u x h k
  unfold TorusOperation.onPoint at e
  refine e.trans ?_
  apply congrArg (fun m => m ≫ a.act)
  apply pullback.hom_ext
  · erw [pullback.lift_fst, pullback.lift_fst]
  · erw [pullback.lift_snd, pullback.lift_snd, hw]

end Cutting.Degeneration.DenseTorusAction

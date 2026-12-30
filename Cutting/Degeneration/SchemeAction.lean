module

public import Cutting.Degeneration.TorusGroup

/-!
# Actions of the group algebra spectrum on schemes

The action is one morphism on a fibre product. We state the diagram
identities on arbitrary maps from a common scheme W. In particular we
may take W to be the whole domain of each diagram and use its projections.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {K : Type} [CommRing K] {X W : Scheme.{0}}

/-- An operation over the ground scheme, before imposing the action laws. -/
structure TorusOperation (π : X ⟶ Spec (CommRingCat.of K)) (Λ : Type) [AddCommGroup Λ] where
  act : pullback (torusBase K Λ) π ⟶ X
  over : act ≫ π = pullback.snd _ _ ≫ π

namespace TorusOperation

variable {Λ : Type} [AddCommGroup Λ] {π : X ⟶ Spec (CommRingCat.of K)}
  (a : TorusOperation π Λ)

def onPoint (t : W ⟶ splitTorus K Λ) (x : W ⟶ X)
    (h : t ≫ torusBase K Λ = x ≫ π) : W ⟶ X :=
  pullback.lift t x h ≫ a.act

@[reassoc]
theorem onPoint_over (t : W ⟶ splitTorus K Λ) (x : W ⟶ X)
    (h : t ≫ torusBase K Λ = x ≫ π) :
    a.onPoint t x h ≫ π = x ≫ π := by
  rw [onPoint, Category.assoc, a.over, pullback.lift_snd_assoc]

/-- Each equality is an equality of scheme morphisms, for every test scheme. -/
def Identity : Prop :=
  ∀ {W : Scheme.{0}} (x : W ⟶ X),
    a.onPoint ((x ≫ π) ≫ torusOne K Λ) x
      (by rw [Category.assoc, torusOne_over, Category.comp_id]) = x

def Associative : Prop :=
  ∀ {W : Scheme.{0}} (t u : W ⟶ splitTorus K Λ) (x : W ⟶ X)
    (h : t ≫ torusBase K Λ = u ≫ torusBase K Λ) (k : u ≫ torusBase K Λ = x ≫ π),
    a.onPoint (pullback.lift t u h ≫ torusMul K Λ) x
        (by rw [Category.assoc, torusMul_over, pullback.lift_fst_assoc, h, k]) =
      a.onPoint t (a.onPoint u x k) (by rw [onPoint_over, h, k])

/-- Equivariance on the entire open torus, as a diagram on T × T. -/
def Extends (j : splitTorus K Λ ⟶ X) (hj : j ≫ π = torusBase K Λ) : Prop :=
  a.onPoint (pullback.fst (torusBase K Λ) (torusBase K Λ))
    (pullback.snd _ _ ≫ j) (by rw [Category.assoc, hj, pullback.condition]) =
    torusMul K Λ ≫ j

end TorusOperation

/-- A torus action with a chosen equivariant dense open immersion. -/
structure DenseTorusAction (π : X ⟶ Spec (CommRingCat.of K)) (Λ : Type) [AddCommGroup Λ]
    extends TorusOperation π Λ where
  identity : toTorusOperation.Identity
  assoc : toTorusOperation.Associative
  ι : splitTorus K Λ ⟶ X
  isOpen : IsOpenImmersion ι
  dense : Dense (Set.range ι)
  ι_over : ι ≫ π = torusBase K Λ
  equivariant : toTorusOperation.Extends ι ι_over

end Cutting.Degeneration

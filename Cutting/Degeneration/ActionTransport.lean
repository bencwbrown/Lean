module

public import Cutting.Degeneration.SchemeAction
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Transport of a dense torus action

An isomorphism over the ground field transports both the action and
the specified equivariant open immersion. We check the action identities
after composing with the isomorphism, on arbitrary scheme-valued points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {K Λ : Type} [CommRing K] [AddCommGroup Λ] {X Y W : Scheme.{0}}
  {π : X ⟶ Spec (CommRingCat.of K)} {ρ : Y ⟶ Spec (CommRingCat.of K)}
  (e : X ≅ Y) (he : e.hom ≫ ρ = π)

namespace TorusOperation

/-- Conjugate the operation by an isomorphism over the base. -/
def ofIso (he : e.hom ≫ ρ = π) (a : TorusOperation ρ Λ) : TorusOperation π Λ where
  act := a.onPoint (pullback.fst (torusBase K Λ) π) (pullback.snd _ _ ≫ e.hom)
    (by rw [Category.assoc, he, pullback.condition]) ≫ e.inv
  over := by
    have hinv : e.inv ≫ π = ρ := by rw [← he, e.inv_hom_id_assoc]
    rw [Category.assoc, hinv, onPoint_over, Category.assoc, he]

theorem ofIso_onPoint (a : TorusOperation ρ Λ) (t : W ⟶ splitTorus K Λ) (x : W ⟶ X)
    (h : t ≫ torusBase K Λ = x ≫ π) :
    (ofIso e he a).onPoint t x h ≫ e.hom = a.onPoint t (x ≫ e.hom)
      (by rw [Category.assoc, he, h]) := by
  simp only [onPoint, ofIso, Category.assoc, e.inv_hom_id, Category.comp_id]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

private theorem onPoint_congr (a : TorusOperation ρ Λ)
    {t t' : W ⟶ splitTorus K Λ} {y y' : W ⟶ Y}
    {h : t ≫ torusBase K Λ = y ≫ ρ} {h' : t' ≫ torusBase K Λ = y' ≫ ρ}
    (ht : t = t') (hy : y = y') : a.onPoint t y h = a.onPoint t' y' h' := by
  subst t' y'
  rfl

theorem ofIso_identity (a : TorusOperation ρ Λ) (ha : a.Identity) :
    (ofIso e he a).Identity := by
  intro W x
  apply (cancel_mono e.hom).mp
  rw [ofIso_onPoint]
  refine Eq.trans ?_ (ha (x ≫ e.hom))
  exact onPoint_congr a (by rw [Category.assoc x e.hom, he]) rfl

theorem ofIso_assoc (a : TorusOperation ρ Λ) (ha : a.Associative) :
    (ofIso e he a).Associative := by
  intro W t u x h k
  apply (cancel_mono e.hom).mp
  rw [ofIso_onPoint, ofIso_onPoint]
  refine (ha t u (x ≫ e.hom) h (by rw [Category.assoc, he, k])).trans ?_
  exact onPoint_congr a rfl (ofIso_onPoint e he a u x k).symm

theorem ofIso_extends (a : TorusOperation ρ Λ) (j : splitTorus K Λ ⟶ Y)
    (hj : j ≫ ρ = torusBase K Λ) (ha : a.Extends j hj)
    (hj' : (j ≫ e.inv) ≫ π = torusBase K Λ) :
    (ofIso e he a).Extends (j ≫ e.inv) hj' := by
  unfold Extends
  apply (cancel_mono e.hom).mp
  rw [ofIso_onPoint, Category.assoc (torusMul K Λ), Category.assoc j, e.inv_hom_id,
    Category.comp_id]
  refine Eq.trans ?_ ha
  exact onPoint_congr a rfl (by simp)

end TorusOperation

/-- Transport the group action and its open orbit to an isomorphic scheme. -/
def DenseTorusAction.ofIso (he : e.hom ≫ ρ = π) (a : DenseTorusAction ρ Λ) :
    DenseTorusAction π Λ where
  toTorusOperation := TorusOperation.ofIso e he a.toTorusOperation
  identity := TorusOperation.ofIso_identity e he _ a.identity
  assoc := TorusOperation.ofIso_assoc e he _ a.assoc
  ι := a.ι ≫ e.inv
  isOpen := by
    have := a.isOpen
    infer_instance
  dense := by
    have hs : Function.Surjective e.inv := fun x =>
      ⟨e.hom x, by rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl⟩
    exact hs.denseRange.comp (show DenseRange a.ι from a.dense) e.inv.continuous
  ι_over := by rw [← he, Category.assoc, e.inv_hom_id_assoc, a.ι_over]
  equivariant := TorusOperation.ofIso_extends e he _ _ _ a.equivariant _

end Cutting.Degeneration

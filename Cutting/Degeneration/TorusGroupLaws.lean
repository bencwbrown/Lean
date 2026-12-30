module

public import Cutting.Degeneration.TorusGroup

/-!
# The group laws on the torus

For every scheme W the identities below are equalities of scheme
morphisms with source W. Taking W to be the relevant fibre product
and the points to be its projections gives the group diagrams.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {K Λ : Type} [CommRing K] [AddCommGroup Λ] {W : Scheme.{0}}
  (t u v : W ⟶ splitTorus K Λ)
  (h : t ≫ torusBase K Λ = u ≫ torusBase K Λ)
  (h' : u ≫ torusBase K Λ = v ≫ torusBase K Λ)

/-- Multiply two points over the same base map via the multiplication morphism. -/
abbrev torusProduct (h : t ≫ torusBase K Λ = u ≫ torusBase K Λ) :=
  pullback.lift t u h ≫ torusMul K Λ

theorem torusProduct_over :
    torusProduct t u h ≫ torusBase K Λ = t ≫ torusBase K Λ := by
  rw [torusProduct, Category.assoc, torusMul_over, pullback.lift_fst_assoc]

theorem torusProduct_char :
    evalChar (specEval (torusProduct t u h)) = evalChar (specEval t) + evalChar (specEval u) :=
  torusPoint_mul t u h

theorem torus_mul_assoc :
    torusProduct (torusProduct t u h) v ((torusProduct_over t u h).trans (h.trans h')) =
      torusProduct t (torusProduct u v h') (h.trans (torusProduct_over u v h').symm) := by
  apply torusPoint_ext
  · rw [torusProduct_over, torusProduct_over, torusProduct_over]
  · rw [torusProduct_char, torusProduct_char, torusProduct_char, torusProduct_char]
    exact AddMonoidHom.ext fun l => add_assoc (evalChar (specEval t) l) (evalChar (specEval u) l)
      (evalChar (specEval v) l)

theorem torus_mul_comm : torusProduct t u h = torusProduct u t h.symm := by
  apply torusPoint_ext
  · rw [torusProduct_over, torusProduct_over, h]
  · rw [torusProduct_char, torusProduct_char]
    exact AddMonoidHom.ext fun l => add_comm (evalChar (specEval t) l) (evalChar (specEval u) l)

theorem torus_one_mul :
    torusProduct ((t ≫ torusBase K Λ) ≫ torusOne K Λ) t
      (by rw [Category.assoc, torusOne_over, Category.comp_id]) = t := by
  apply torusPoint_ext
  · rw [torusProduct_over, Category.assoc, torusOne_over, Category.comp_id]
  · rw [torusProduct_char, torusPoint_one]
    exact AddMonoidHom.ext fun l => zero_add (evalChar (specEval t) l)

theorem torus_mul_one :
    torusProduct t ((t ≫ torusBase K Λ) ≫ torusOne K Λ)
      (by rw [Category.assoc, torusOne_over, Category.comp_id]) = t := by
  rw [torus_mul_comm, torus_one_mul]

theorem torus_inv_mul :
    torusProduct (t ≫ torusInv K Λ) t (by rw [Category.assoc, torusInv_over]) =
      (t ≫ torusBase K Λ) ≫ torusOne K Λ := by
  apply torusPoint_ext
  · rw [torusProduct_over, Category.assoc, torusInv_over, Category.assoc,
      torusOne_over, Category.comp_id]
  · rw [torusProduct_char, torusPoint_inv, torusPoint_one]
    exact AddMonoidHom.ext fun l => neg_add_cancel (evalChar (specEval t) l)

theorem torus_mul_inv :
    torusProduct t (t ≫ torusInv K Λ) (by rw [Category.assoc, torusInv_over]) =
      (t ≫ torusBase K Λ) ≫ torusOne K Λ := by
  rw [torus_mul_comm, torus_inv_mul]

end Cutting.Degeneration

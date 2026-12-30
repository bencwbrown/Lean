module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Characters on split subalgebras

An additive retraction commuting with multiplication by elements of
the subalgebra keeps extended proper ideals proper. For finite type
algebras over an algebraically closed field, passing to a maximal ideal
then provides an extension of each character.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]
  (A : Subalgebra k B) (P : B →+ A)
  (hs : ∀ x : A, P x.val = x)
  (hm : ∀ (x : A) (y : B), P (x.val * y) = x * P y)

include hs hm in
theorem split_extends_proper (I : Ideal A) (hi : I ≠ ⊤) :
    Ideal.span (Subtype.val '' (I : Set A)) ≠ (⊤ : Ideal B) := by
  have h (b : B) (hb : b ∈ Ideal.span (Subtype.val '' (I : Set A))) :
      ∀ y : B, P (b * y) ∈ I := by
    induction hb using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x,hx,rfl⟩ := hx
      intro y
      rw [hm, mul_comm]
      exact Ideal.mul_mem_left I _ hx
    | zero => intro y; rw [zero_mul, map_zero]; exact I.zero_mem
    | add _ _ _ _ h₁ h₂ =>
      intro y
      rw [add_mul, map_add]
      exact I.add_mem (h₁ y) (h₂ y)
    | smul a b _ hb =>
      intro y
      rw [smul_eq_mul, mul_comm a b, mul_assoc]
      exact hb _
  intro he
  have h₁ := h 1 (he.symm ▸ Submodule.mem_top) 1
  rw [one_mul, show P 1 = 1 from hs 1] at h₁
  exact hi (I.eq_top_iff_one.mpr h₁)

variable [IsAlgClosed k] [Algebra.FiniteType k B]

theorem character_vanishing_on_ideal (I : Ideal B) (hI : I ≠ ⊤) :
    ∃ ψ : B →ₐ[k] k, ∀ b ∈ I, ψ b = 0 := by
  obtain ⟨m,hm,hIm⟩ := Ideal.exists_le_maximal I hI
  let := Ideal.Quotient.field m
  let := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  let := Algebra.IsAlgebraic.of_finite k (B ⧸ m)
  let e : B ⧸ m →ₐ[k] k := IsAlgClosed.lift
  refine ⟨e.comp (Ideal.Quotient.mkₐ k m), fun b hb => ?_⟩
  have he : Ideal.Quotient.mkₐ k m b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIm hb)
  rw [AlgHom.comp_apply, he, map_zero]

include hs hm in
theorem split_character_lift (φ : A →ₐ[k] k) :
    ∃ ψ : B →ₐ[k] k, ∀ x : A, ψ x.val = φ x := by
  let I := RingHom.ker φ.toRingHom
  have hi : I ≠ ⊤ := by
    intro h
    have he : φ 1 = 0 := show (1 : A) ∈ I from h.symm ▸ Submodule.mem_top
    exact one_ne_zero ((map_one φ).symm.trans he)
  obtain ⟨ψ,hψ⟩ := character_vanishing_on_ideal
    (k := k) _ (split_extends_proper A P hs hm I hi)
  refine ⟨ψ, fun x => ?_⟩
  have hx : x - algebraMap k A (φ x) ∈ I := by
    change φ (x - algebraMap k A (φ x)) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  have he := hψ _ (Ideal.subset_span ⟨_, hx, rfl⟩)
  change ψ (x.val - algebraMap k B (φ x)) = 0 at he
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at he
  exact he

end Cutting.Degeneration

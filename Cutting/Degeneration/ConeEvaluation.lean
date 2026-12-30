module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Jacobson.Ring

/-!
# Separating a closed set in a finite type affine algebra

The Jacobson property gives a maximal ideal avoiding one specified
element. The residue field at that ideal equals the ground field.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

theorem eval_away_from_prime (K : Type) [Field K] [Algebra K R]
    [IsAlgClosed K] [Algebra.FiniteType K R] (p : Ideal R) [hp : p.IsPrime]
    (a : R) (ha : a ∉ p) :
    ∃ f : R →ₐ[K] K, p ≤ RingHom.ker f.toRingHom ∧ f a ≠ 0 := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  obtain ⟨m,hm,hmax,hn⟩ : ∃ m : Ideal R, p ≤ m ∧ m.IsMaximal ∧ a ∉ m := by
    by_contra! h
    apply ha
    have h' : a ∈ p.jacobson := Ideal.mem_sInf.mpr fun J hJ => h J hJ.1 hJ.2
    rwa [← Ideal.radical_eq_jacobson, hp.radical] at h'
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite K (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  let g : (R ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  refine ⟨g.comp (Ideal.Quotient.mkₐ K m), fun x hx => ?_, ?_⟩
  · change g (Ideal.Quotient.mk m x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hm hx),map_zero]
  · intro he
    apply hn
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact g.injective (he.trans (map_zero g).symm)

end Cutting.Degeneration

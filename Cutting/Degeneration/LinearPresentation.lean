module

public import Cutting.Degeneration.Scaled
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Presenting a degree-one generated algebra by homogeneous coordinates

The image of the degree-m part of the polynomial ring is contained
in the m-th graded piece. For the reverse inclusion, first lift through
the surjective evaluation homomorphism and then project to degree m.
-/

@[expose] public noncomputable section

open MvPolynomial
namespace Cutting.Degeneration

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R B σ : Type} [CommRing R] [CommRing B] [Algebra R B]
  (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] (x : σ → B)

theorem aeval_piece (hx : ∀ i, x i ∈ ℬ 1) (m : ℕ) :
    (homogeneousSubmodule σ R m).map (aeval x).toLinearMap ≤ ℬ m := by
  have h₁ : (homogeneousSubmodule σ R 1).map (aeval x).toLinearMap ≤ ℬ 1 := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp,
      Submodule.span_le, Set.range_subset_iff]
    intro i
    simpa using hx i
  rw [← homogeneousSubmodule_one_pow, Submodule.map_pow]
  induction m with
  | zero => rw [pow_zero, Submodule.one_le]; exact SetLike.one_mem_graded ℬ
  | succ m ih =>
    rw [pow_succ]
    exact Submodule.mul_le.mpr fun _ ha _ hb => SetLike.mul_mem_graded (ih ha) (h₁ hb)

def aevalGraded (hx : ∀ i, x i ∈ ℬ 1) : homogeneousSubmodule σ R →+*ᵍ ℬ where
  toRingHom := (aeval x).toRingHom
  map_mem := fun {m _a} ha => aeval_piece ℬ x hx m (Submodule.mem_map_of_mem ha)

def linearPresentation (hx : ∀ i, x i ∈ ℬ 1) (ht : Algebra.adjoin R (Set.range x) = ⊤) :
    Scaled (homogeneousSubmodule σ R) ℬ 1 where
  hom := aeval x
  pos := one_pos
  mem := by
    intro m a ha
    rw [mul_one]
    exact (aevalGraded ℬ x hx).map_mem ha
  onto := by
    intro m b hb
    rw [mul_one] at hb
    have hs : Function.Surjective (aeval (R := R) x) := by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, ht]
    obtain ⟨a, ha⟩ := hs b
    let g := aevalGraded ℬ x hx
    refine ⟨_, (DirectSum.decompose (homogeneousSubmodule σ R) a m).property, ?_⟩
    change g (DirectSum.decompose (homogeneousSubmodule σ R) a m) = b
    have hgb : g a = b := ha
    rw [g.map_directSumDecompose, hgb, DirectSum.decompose_of_mem_same ℬ hb]

omit [GradedAlgebra ℬ] in
/-- Padding by zero allows projective space of nonnegative dimension even for an empty Proj. -/
theorem finite_coordinates (s : Finset B) (hs : ∀ b ∈ s, b ∈ ℬ 1)
    (ht : Algebra.adjoin R (s : Set B) = ⊤) :
    ∃ (n : ℕ) (x : Fin (n+1) → B), (∀ i, x i ∈ ℬ 1) ∧ Algebra.adjoin R (Set.range x) = ⊤ := by
  classical
  let t := insert (0 : B) s
  have hpos : 0 < t.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  let e : Fin (t.card - 1 + 1) ≃ ↥t :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥t = t.card - 1 + 1 by
      rw [Fintype.card_coe, Nat.sub_add_cancel hpos])).symm
  refine ⟨t.card - 1, fun i => (e i).val, fun i => ?_, top_unique ?_⟩
  · change (e i).val ∈ ℬ 1
    rcases Finset.mem_insert.mp (e i).property with hz | h
    · rw [hz]; exact (ℬ 1).zero_mem
    · exact hs _ h
  · rw [← ht]
    apply Algebra.adjoin_mono
    intro b hb
    let y : ↥t := ⟨b, Finset.mem_insert_of_mem hb⟩
    exact ⟨e.symm y, by simp [y]⟩

end Cutting.Degeneration

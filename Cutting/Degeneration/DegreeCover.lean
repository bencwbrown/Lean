module

public import Cutting.Degeneration.ProjectiveFamily

/-!
# Covers by homogeneous elements of one degree

The Veronese generators give charts on the original Proj as well. If a
point contains every element of degree N, it contains every element of
positive degree divisible by N. Taking N-th powers then rules out all
the standard charts through the point.
-/

@[expose] public noncomputable section

open AlgebraicGeometry
namespace Cutting.Degeneration

/-- At each point some element of degree N is nonvanishing. -/
def CoversDegree {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (N : ℕ) : Prop :=
  ∀ x : Proj 𝒜, ∃ a : 𝒜 N, x ∈ Proj.basicOpen 𝒜 a.val

section Graded

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ]

/-- Modulo an ideal containing the positive-degree generators of a
subalgebra, every element of that subalgebra equals its constant term. -/
private theorem sub_projZero_mem {s : Set B} {N : ℕ} (hN : 0 < N)
    (hs : ∀ y ∈ s, y ∈ ℬ N) (I : Ideal B) (hI : ∀ y ∈ s, y ∈ I)
    (x : B) (hx : x ∈ Algebra.adjoin R s) :
    x - GradedRing.projZeroRingHom ℬ x ∈ I := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [GradedRing.projZeroRingHom_apply, DirectSum.decompose_of_mem_ne ℬ (hs y hy) hN.ne',
      sub_zero]
    exact hI y hy
  | algebraMap r =>
    have hr : algebraMap R B r ∈ ℬ 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (ℬ 0).smul_mem _ (SetLike.one_mem_graded ℬ)
    rw [GradedRing.projZeroRingHom_apply, DirectSum.decompose_of_mem_same ℬ hr, sub_self]
    exact zero_mem I
  | add _ _ _ _ hx hy =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    have h := add_mem (Ideal.mul_mem_left I x hy)
      (Ideal.mul_mem_right (GradedRing.projZeroRingHom ℬ y) I hx)
    rwa [mul_sub, sub_mul, sub_add_sub_cancel, ← map_mul] at h

theorem coversDegree_of_generators (N : ℕ) (hN : 0 < N) (s : Finset B)
    (hs : ∀ y ∈ s, y ∈ ℬ N)
    (hgen : ∀ m : ℕ, ∀ y ∈ ℬ (m * N), y ∈ Algebra.adjoin R (s : Set B)) :
    CoversDegree ℬ N := by
  intro x
  by_contra! hx
  have hI : ∀ y ∈ (s : Set B), y ∈ x.asHomogeneousIdeal.toIdeal := by
    intro y hy
    exact not_not.mp (hx ⟨y, hs y hy⟩)
  obtain ⟨i, hi⟩ := (Scaled.allCharts ℬ).covers x
  have hp : i.2.val ^ N ∈ ℬ (i.1.val * N) := by
    rw [Nat.mul_comm]
    exact SetLike.pow_mem_graded N i.2.property
  have h := sub_projZero_mem ℬ hN hs _ hI _ (hgen _ _ hp)
  rw [GradedRing.projZeroRingHom_apply, DirectSum.decompose_of_mem_ne ℬ hp
    (Nat.mul_pos i.1.property hN).ne', sub_zero] at h
  change x ∈ Proj.basicOpen ℬ i.2.val at hi
  rw [← Proj.basicOpen_pow ℬ _ N hN, Proj.mem_basicOpen] at hi
  exact hi h

/-- One common divisibility bound works for the whole Proj. -/
theorem exists_coversDegree [Algebra.FiniteType R B]
    (h₀ : Function.Bijective (algebraMap R (ℬ 0))) :
    ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, 0 < N → D ∣ N → CoversDegree ℬ N := by
  obtain ⟨D, hD, h⟩ := exists_veronese_generators ℬ h₀
  refine ⟨D, hD, fun N hN hd => ?_⟩
  obtain ⟨s, hs, hgen⟩ := h N hN hd
  exact coversDegree_of_generators ℬ N hN s hs hgen

end Graded

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [Field K] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

set_option maxHeartbeats 500000 in
/-- The same degrees give covers over the whole affine parameter line. -/
theorem family_coversDegree
    (hb : ∀ x y, (∀ i, (lam + L x) i ≤ (lam + L y) i) → x = y) :
    ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, 0 < N → D ∣ N →
      @CoversDegree (Polynomial K) (ray (family A) L lam d (axis_linear _ _)) _ _ _
        (familyGrade A L lam d) (rayGradedAlgebra (family A) L lam d (axis_linear _ _)) N :=
  @exists_coversDegree (Polynomial K) (ray (family A) L lam d (axis_linear _ _)) _ _ _
    (familyGrade A L lam d) (rayGradedAlgebra (family A) L lam d (axis_linear _ _))
    (ray_finiteType (family A) L lam d (axis_linear _ _))
    (rayGrade_zero_bijective (family A) L lam d (axis_linear _ _) hb)

end Cutting.Degeneration

module

public import Mathlib.RingTheory.GradedAlgebra.FiniteType
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Generation of sufficiently divisible Veronese algebras

Let positive homogeneous generators have degrees dᵢ, and let L be a
common multiple. Once the weight exceeds (#generators) L we can remove
a pure power of weight L. Repeating this extracts a factor of weight N
from every monomial of weight m N, m ≥ 2, as soon as N is a large enough
multiple of L. We choose the common divisibility bound D = (s + 1) L
for s generators, which works even for s = 0. Projecting the span of all
monomials to a homogeneous component then proves generation even in the
presence of relations.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration
namespace Veronese

variable {ι : Type} [Fintype ι] (d : ι → ℕ)

def weight (a : ι → ℕ) : ℕ := ∑ i, a i * d i

theorem weight_add (a b : ι → ℕ) : weight d (a + b) = weight d a + weight d b := by
  simp only [weight, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Remove q successive blocks of weight L, leaving all exponents nonnegative. -/
theorem extract_blocks (hd : ∀ i, 0 < d i) (L : ℕ) (hL : 0 < L) (hdL : ∀ i, d i ∣ L)
    (q : ℕ) (a : ι → ℕ) (ha : Fintype.card ι * L + q * L ≤ weight d a) :
    ∃ b c, a = b + c ∧ weight d b = q * L := by
  classical
  induction q generalizing a with
  | zero => exact ⟨0, a, (zero_add a).symm, by simp [weight]⟩
  | succ q ih =>
    rw [Nat.succ_mul] at ha ⊢
    obtain ⟨i, hi⟩ : ∃ i, L ≤ a i * d i := by
      by_contra! h
      have hu : weight d a ≤ Fintype.card ι * L := by
        simpa [weight] using
          (Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).le)
      omega
    obtain ⟨k, hk⟩ := hdL i
    let u : ι → ℕ := Pi.single i k
    have hu : weight d u = L := by
      simp [u, weight, Pi.single_apply, hk, mul_comm]
    have hua : u ≤ a := by
      intro j
      by_cases h : i = j
      · subst j
        have hk' : k ≤ a i := by
          apply (Nat.mul_le_mul_right_iff (hd i)).mp
          rwa [mul_comm k, ← hk]
        simpa [u] using hk'
      · simp [u, Ne.symm h]
    have hadd : a - u + u = a := funext fun j => Nat.sub_add_cancel (hua j)
    have hsum := weight_add d (a - u) u
    rw [hadd, hu] at hsum
    obtain ⟨b, c, hbc, hb⟩ := ih (a - u) (by omega)
    refine ⟨b + u, c, ?_, by rw [weight_add, hb, hu]⟩
    rw [add_right_comm, ← hbc, hadd]

theorem le_weight (hd : ∀ i, 0 < d i) (a : ι → ℕ) (i : ι) : a i ≤ weight d a :=
  (Nat.le_mul_of_pos_right (a i) (hd i)).trans
    (Finset.single_le_sum (f := fun j => a j * d j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (v : ι → B)

/-- A fixed degree contains only finitely many products of the chosen generators. -/
theorem finite_monomials (hd : ∀ i, 0 < d i) (N : ℕ) :
    Set.Finite {x : B | ∃ a : ι → ℕ, weight d a = N ∧ ∏ i, v i ^ a i = x} := by
  apply (Set.finite_range (fun a : ι → Fin (N+1) => ∏ i, v i ^ (a i).val)).subset
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨fun i => ⟨a i, Nat.lt_succ_of_le ((le_weight d hd a i).trans_eq ha)⟩, rfl⟩

/-- Every product of degree a multiple of N is built from products of degree N. -/
theorem monomial_mem (hd : ∀ i, 0 < d i) (L : ℕ) (hL : 0 < L) (hdL : ∀ i, d i ∣ L)
    (N : ℕ) (hLN : L ∣ N) (hN : Fintype.card ι * L ≤ N)
    (S : Subalgebra R B) (hS : ∀ a, weight d a = N → ∏ i, v i ^ a i ∈ S)
    (m : ℕ) (a : ι → ℕ) (ha : weight d a = m * N) :
    ∏ i, v i ^ a i ∈ S := by
  induction m generalizing a with
  | zero =>
    rw [zero_mul] at ha
    have hzero : ∀ i, a i = 0 := fun i =>
      Nat.eq_zero_of_le_zero ((le_weight d hd a i).trans_eq ha)
    simp [hzero]
  | succ m ih =>
    by_cases hm : m = 0
    · exact hS a (by simpa [hm] using ha)
    obtain ⟨q, hq⟩ := hLN
    have hq' : q * L = N := by rw [mul_comm, ← hq]
    rw [Nat.succ_mul] at ha
    have hmul : N ≤ m * N := Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero hm)
    obtain ⟨b, c, rfl, hb⟩ := extract_blocks d hd L hL hdL q a (by omega)
    rw [hq'] at hb
    rw [weight_add, hb] at ha
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    exact S.mul_mem (hS b hb) (ih c (by omega))

variable (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ]

theorem monomial_degree (hv : ∀ i, v i ∈ ℬ (d i)) (a : ι → ℕ) :
    ∏ i, v i ^ a i ∈ ℬ (weight d a) := by
  simpa only [weight, smul_eq_mul] using
    (SetLike.prod_pow_mem_graded ℬ d v (F := Finset.univ) a fun i _ => hv i)

omit [Fintype ι] in
/-- Degree-zero coefficients can be replaced by base coefficients. -/
theorem generators_over_base (h₀ : Function.Surjective (algebraMap R (ℬ 0)))
    (hgen : Algebra.adjoin (ℬ 0) (Set.range v) = ⊤) :
    Algebra.adjoin R (Set.range v) = ⊤ := by
  apply top_unique
  intro x hx₀
  clear hx₀
  have hx : x ∈ Algebra.adjoin (ℬ 0) (Set.range v) := by rw [hgen]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    obtain ⟨c, rfl⟩ := h₀ r
    exact (Algebra.adjoin R (Set.range v)).algebraMap_mem c
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | mul _ _ _ _ hx hy => exact mul_mem hx hy

/-- Project a spanning family of arbitrary products to the required grade. -/
theorem piece_mem (hv : ∀ i, v i ∈ ℬ (d i))
    (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (D : ℕ) (S : Subalgebra R B)
    (hm : ∀ a : ι → ℕ, weight d a = D → ∏ i, v i ^ a i ∈ S)
    (x : B) (hx : x ∈ ℬ D) : x ∈ S := by
  have hspan : x ∈ Submodule.span R (Submonoid.closure (Set.range v) : Set B) := by
    rw [← Algebra.adjoin_eq_span, hgen]
    trivial
  suffices H : GradedAlgebra.proj ℬ D x ∈ S by
    rwa [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same ℬ hx] at H
  clear hx
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := Submonoid.exists_of_mem_closure_range v x hx
    rw [GradedAlgebra.proj_apply]
    by_cases h : weight d a = D
    · rw [← h, DirectSum.decompose_of_mem_same ℬ (monomial_degree d v ℬ hv a)]
      exact hm a h
    · rw [DirectSum.decompose_of_mem_ne ℬ (monomial_degree d v ℬ hv a) h]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r _ _ hx => rw [map_smul]; exact S.smul_mem hx r

end Veronese

open Veronese in
/-- After one fixed divisibility condition, every positive Veronese is
generated over R by a finite set of elements in its first degree. -/
theorem exists_veronese_generators {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] [Algebra.FiniteType R B]
    (h₀ : Function.Bijective (algebraMap R (ℬ 0))) :
    ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, 0 < N → D ∣ N → ∃ s : Finset B,
      (∀ x ∈ s, x ∈ ℬ N) ∧ ∀ m : ℕ, ∀ x ∈ ℬ (m * N), x ∈ Algebra.adjoin R (s : Set B) := by
  classical
  let _ : IsScalarTower R (ℬ 0) B := by
    constructor
    intro r x y
    change (r • x.val) * y = r • (x.val * y)
    exact smul_mul_assoc r _ _
  let _ := Algebra.FiniteType.of_restrictScalars_finiteType R (ℬ 0) B
  obtain ⟨s, hs, hs'⟩ := GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero ℬ
  choose d hd hv using Subtype.forall'.mp hs'
  let v : s → B := Subtype.val
  have hgen : Algebra.adjoin R (Set.range v) = ⊤ :=
    generators_over_base v ℬ h₀.surjective (by simpa [v] using hs)
  let L := ∏ i, d i
  have hpos (i : s) : 0 < d i := Nat.pos_of_ne_zero (hd i)
  have hL : 0 < L := Finset.prod_pos fun i _ => hpos i
  have hdL (i : s) : d i ∣ L := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  refine ⟨(Fintype.card s + 1) * L, Nat.mul_pos (Nat.succ_pos _) hL, ?_⟩
  intro N hn hdiv
  have hLN : L ∣ N := dvd_trans (dvd_mul_left _ _) hdiv
  have hN : Fintype.card s * L ≤ N :=
    (Nat.mul_le_mul_right L (Nat.le_succ _)).trans (Nat.le_of_dvd hn hdiv)
  let hfin := finite_monomials d v hpos N
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := hfin.mem_toFinset.mp hx
    rw [← ha]
    exact monomial_degree d v ℬ hv a
  · intro m
    apply piece_mem d v ℬ hv hgen
    apply monomial_mem d v hpos L hL hdL N hLN hN
    intro a ha
    exact Algebra.subset_adjoin (hfin.mem_toFinset.mpr ⟨a, ha, rfl⟩)

end Cutting.Degeneration

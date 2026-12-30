module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Invariant polynomials and the cut filtration (Part II, Lemma 5.5)

An invariant polynomial has coefficient of weight h − j at y^j. We recover
the filtered section by setting y = 1. To see that no coefficients are
lost, apply rotation by 2, whose distinct integral powers distinguish all
weights. The argument permits negative weights and requires no dimension bound.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
  (E : Submodule K R) (rot : Kˣ → R →ₗ[K] R)

/-- Weight i in the space of sections E, using the pullback action. -/
def rotationSpace (i : ℤ) : Submodule K R where
  carrier := {x | x ∈ E ∧ ∀ c : Kˣ, rot c x = ((c : K) ^ i) • x}
  zero_mem' := ⟨E.zero_mem, by intro c; rw [map_zero, smul_zero]⟩
  add_mem' := fun hx hy => ⟨E.add_mem hx.1 hy.1, fun c => by
    rw [map_add, hx.2 c, hy.2 c, smul_add]⟩
  smul_mem' := fun r _ hx => ⟨E.smul_mem r hx.1, fun c => by
    rw [map_smul, hx.2 c, smul_comm]⟩

theorem mem_rotationSpace_iff (i : ℤ) (x : R) :
    x ∈ rotationSpace E rot i ↔ x ∈ E ∧ ∀ c : Kˣ, rot c x = ((c : K) ^ i) • x := Iff.rfl

variable (h : ℕ)

/-- The internal sum of all rotation weights at most h. -/
def cutFiltration : Submodule K R :=
  ⨆ i : ℤ, ⨆ (_ : i ≤ (h : ℤ)), rotationSpace E rot i

theorem mem_cutFiltration_of_weight {i : ℤ} {x : R} (hi : i ≤ (h : ℤ))
    (hx : x ∈ rotationSpace E rot i) : x ∈ cutFiltration E rot h :=
  (le_iSup₂ (f := fun j : ℤ => fun _ : j ≤ (h : ℤ) => rotationSpace E rot j) i hi) hx

/-- The coefficient form of cutting invariance in the trivialisation by 1_d. -/
def invariantPoly : Submodule K R[X] where
  carrier := {p | ∀ j : ℕ, p.coeff j ∈ rotationSpace E rot ((h : ℤ) - j)}
  zero_mem' j := by rw [coeff_zero]; exact Submodule.zero_mem _
  add_mem' hp hq j := by rw [coeff_add]; exact Submodule.add_mem _ (hp j) (hq j)
  smul_mem' c _ hp j := (rotationSpace E rot ((h : ℤ) - j)).smul_mem c (hp j)

theorem mem_invariantPoly_iff (p : R[X]) :
    p ∈ invariantPoly E rot h ↔
      ∀ j : ℕ, p.coeff j ∈ rotationSpace E rot ((h : ℤ) - j) := Iff.rfl

theorem monomial_mem_invariantPoly {i : ℤ} {x : R} (hi : i ≤ (h : ℤ))
    (hx : x ∈ rotationSpace E rot i) :
    monomial ((h : ℤ) - i).toNat x ∈ invariantPoly E rot h := by
  intro j
  rw [coeff_monomial, Finsupp.single_apply]
  split
  · rw [show (h : ℤ) - j = i by omega]
    exact hx
  · exact Submodule.zero_mem _

theorem invariantPoly_eval_mem (p : R[X]) (hp : p ∈ invariantPoly E rot h) :
    p.eval 1 ∈ cutFiltration E rot h := by
  simp only [eval_eq_sum, sum_def, one_pow, mul_one]
  exact Submodule.sum_mem _ fun j _ =>
    mem_cutFiltration_of_weight E rot h (sub_le_self _ (Int.natCast_nonneg j)) (hp j)

/-- Restriction to y = 1. -/
def invariantPolyEval : invariantPoly E rot h →ₗ[K] cutFiltration E rot h where
  toFun p := ⟨p.val.eval 1, invariantPoly_eval_mem E rot h p.val p.property⟩
  map_add' _ _ := Subtype.ext eval_add
  map_smul' c p := Subtype.ext (eval_smul c p.val 1)

theorem invariantPolyEval_surjective : Function.Surjective (invariantPolyEval E rot h) := by
  let f := (cutFiltration E rot h).subtype.comp (invariantPolyEval E rot h)
  have hle : cutFiltration E rot h ≤ LinearMap.range f := by
    refine iSup₂_le fun i hi => ?_
    intro x hx
    refine ⟨⟨_, monomial_mem_invariantPoly E rot h hi hx⟩, ?_⟩
    change (monomial ((h : ℤ) - i).toNat x).eval 1 = x
    rw [eval_monomial, one_pow, mul_one]
  intro x
  obtain ⟨p, hp⟩ := hle x.property
  exact ⟨p, Subtype.ext hp⟩

variable [CharZero K]

/-- Distinct integral weights form a direct sum. For an index i, subtract
2^(wt i) times the relation from its rotation by 2 to eliminate the i-th term. -/
theorem rotationSpace_sum_eq_zero {α : Type*} (s : Finset α) (wt : α → ℤ)
    (hw : Function.Injective wt) (a : α → R)
    (ha : ∀ j ∈ s, a j ∈ rotationSpace E rot (wt j))
    (hs : ∑ j ∈ s, a j = 0) : ∀ j ∈ s, a j = 0 := by
  classical
  let c : Kˣ := Units.mk0 ((2 : ℚ) : K) (by simp)
  let w := fun j => (c : K) ^ wt j
  have inj : Function.Injective w := by
    intro i j hij
    apply hw
    apply zpow_right_injective₀ (a := (2 : ℚ)) (by decide) (by decide)
    apply Rat.cast_injective (α := K)
    rw [Rat.cast_zpow, Rat.cast_zpow]
    exact hij
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
    have he : ∑ j ∈ insert i s, (w j - w i) • a j = 0 := by
      calc
        _ = rot c (∑ j ∈ insert i s, a j) - w i • ∑ j ∈ insert i s, a j := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j hj => by rw [sub_smul, (ha j hj).2 c]
        _ = 0 := by rw [hs, map_zero, smul_zero, sub_zero]
    rw [Finset.sum_insert hi, sub_self, zero_smul, zero_add] at he
    have hb := ih (fun j => (w j - w i) • a j)
      (fun j hj => Submodule.smul_mem _ _ (ha j (Finset.mem_insert_of_mem hj))) he
    have hz (j) (hj : j ∈ s) : a j = 0 := by
      have hne : w j - w i ≠ 0 := by
        intro hji
        exact hi (inj (sub_eq_zero.mp hji) ▸ hj)
      have hz := congrArg (fun x : R => (w j - w i)⁻¹ • x) (hb j hj)
      simpa only [inv_smul_smul₀ hne, smul_zero] using hz
    rw [Finset.sum_insert hi, Finset.sum_eq_zero hz, add_zero] at hs
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hs
    · exact hz j hj

theorem invariantPolyEval_injective : Function.Injective (invariantPolyEval E rot h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have hs : p.val.eval 1 = 0 := congrArg Subtype.val hp
  simp only [eval_eq_sum, sum_def, one_pow, mul_one] at hs
  have hz := rotationSpace_sum_eq_zero E rot p.val.support (fun j : ℕ => (h : ℤ) - j)
    (by intro i j hij; dsimp at hij; omega) p.val.coeff (fun j _ => p.property j) hs
  apply Subtype.ext
  ext j
  rw [Submodule.coe_zero, coeff_zero]
  by_contra hne
  exact hne (hz j (mem_support_iff.mpr hne))

/-- Homogenisation in the auxiliary variable, inverse to evaluation at one. -/
def invariantPolyEquiv : cutFiltration E rot h ≃ₗ[K] invariantPoly E rot h :=
  (LinearEquiv.ofBijective (invariantPolyEval E rot h)
    ⟨invariantPolyEval_injective E rot h, invariantPolyEval_surjective E rot h⟩).symm

theorem invariantPolyEquiv_symm_apply (p : invariantPoly E rot h) :
    ((invariantPolyEquiv E rot h).symm p).val = p.val.eval 1 := rfl

theorem invariantPolyEquiv_weight {i : ℤ} {x : R} (hi : i ≤ (h : ℤ))
    (hx : x ∈ rotationSpace E rot i) :
    (invariantPolyEquiv E rot h ⟨x, mem_cutFiltration_of_weight E rot h hi hx⟩).val =
      monomial ((h : ℤ) - i).toNat x := by
  let q : invariantPoly E rot h := ⟨_, monomial_mem_invariantPoly E rot h hi hx⟩
  suffices invariantPolyEquiv E rot h ⟨x, mem_cutFiltration_of_weight E rot h hi hx⟩ = q
    from congrArg Subtype.val this
  apply (invariantPolyEquiv E rot h).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [invariantPolyEquiv_symm_apply]
  exact (show x = (monomial ((h : ℤ) - i).toNat x).eval 1 by simp)

section Naturality

variable (F : R →ₗ[K] R)
  (hF : ∀ i x, x ∈ rotationSpace E rot i → F x ∈ rotationSpace E rot i)

omit [CharZero K] in
include hF in
theorem cutFiltration_map_mem {x : R} (hx : x ∈ cutFiltration E rot h) :
    F x ∈ cutFiltration E rot h := by
  have hle : cutFiltration E rot h ≤ (cutFiltration E rot h).comap F := by
    refine iSup₂_le fun i hi => ?_
    intro x hx
    exact mem_cutFiltration_of_weight E rot h hi (hF i x hx)
  exact hle hx

include hF in
/-- Any linear map preserving rotation weights acts coefficient by coefficient
after homogenisation. This applies in particular to residual torus pullback. -/
theorem invariantPolyEquiv_natural (x y : cutFiltration E rot h) (he : y.val = F x.val)
    (j : ℕ) :
    (invariantPolyEquiv E rot h y).val.coeff j =
      F ((invariantPolyEquiv E rot h x).val.coeff j) := by
  let e := invariantPolyEquiv E rot h
  let p := (e x).val
  let q := ∑ n ∈ p.support, monomial n (F (p.coeff n))
  have hq (n : ℕ) : q.coeff n = F (p.coeff n) := by
    unfold q
    rw [finsetSum_coeff, Finset.sum_eq_single n]
    · simp
    · intro k _ hk
      simp [coeff_monomial, Ne.symm hk]
    · intro hn
      have hz : p.coeff n = 0 := by
        by_contra hne
        exact hn (mem_support_iff.mpr hne)
      simp [hz]
  have hmem : q ∈ invariantPoly E rot h := by
    intro n
    rw [hq]
    exact hF _ _ ((e x).property n)
  have heval : p.eval 1 = x.val :=
    congrArg Subtype.val (e.symm_apply_apply x)
  have hy : e y = ⟨q, hmem⟩ := by
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change y.val = q.eval 1
    rw [he, ← heval]
    simp only [q, eval_finsetSum, eval_monomial, one_pow, mul_one]
    simp only [eval_eq_sum, sum_def, one_pow, mul_one, map_sum]
  change (e y).val.coeff j = F (p.coeff j)
  rw [hy]
  exact hq j

end Naturality

end Cutting.Hypertoric

module

public import Cutting.Degeneration.PairWeights
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Evaluating the tagged pair algebra

A character consists of the two arrays of paired coordinates, the
coefficients (including the auxiliary variable), and the tag. Evaluation
is continuous in all these coordinates, including at vanishing pairs.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric AddMonoidAlgebra

open MvPolynomial

variable {ι : Type} {n : ℕ} (F : ι → Coeff ℂ n) (z : (ι ⊕ ι) → ℂ)
  (q : Fin (n+1) → ℂ) (h : ∀ i, z (.inl i) * z (.inr i) = eval q (F i)) (b : ℂ)

include h in
theorem pairValue_relations :
    relations F ≤ RingHom.ker (eval₂Hom (eval q) z) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply RingHom.mem_ker.mpr
  rw [map_sub, map_mul, eval₂Hom_X', eval₂Hom_X', eval₂Hom_C, h, sub_self]

def pairValue (h : ∀ i, z (.inl i) * z (.inr i) = eval q (F i)) : PairRing F →+* ℂ :=
  Ideal.Quotient.lift (relations F) (eval₂Hom (eval q) z)
    (fun _ hx => RingHom.mem_ker.mp (pairValue_relations F z q h hx))

theorem pairValue_mk (f : MvPolynomial (ι ⊕ ι) (Coeff ℂ n)) :
    pairValue F z q h (Ideal.Quotient.mk _ f) = eval₂Hom (eval q) z f := rfl

def pairPoint (h : ∀ i, z (.inl i) * z (.inr i) = eval q (F i)) (b : ℂ) :
    Tagged F →ₐ[ℂ] ℂ where
  toRingHom := liftNCRingHom (pairValue F z q h) (powersHom ℂ b) (fun _ _ => Commute.all _ _)
  commutes' a := by
    change liftNCRingHom (pairValue F z q h) (powersHom ℂ b) (fun _ _ => Commute.all _ _)
      (single 0 (Ideal.Quotient.mk (relations F) (C (C a)))) = a
    rw [liftNCRingHom_single, pairValue_mk, eval₂Hom_C, eval_C, powersHom_apply]
    change a * b ^ 0 = a
    rw [pow_zero, mul_one]

theorem pairPoint_single (m : ℕ) (v : PairRing F) :
    pairPoint F z q h b (single m v) = pairValue F z q h v * b^m := by
  change liftNCRingHom (pairValue F z q h) (powersHom ℂ b) (fun _ _ => Commute.all _ _)
    (single m v) = _
  rw [liftNCRingHom_single]
  rfl

theorem pairPoint_raw [Fintype ι] (m : ℕ) (e : (ι ⊕ ι) →₀ ℕ) (k : Fin (n+1) →₀ ℕ) :
    pairPoint F z q h b (single m (raw F e k)) =
      (∏ i, z i ^ e i) * (∏ j, q j ^ k j) * b ^ m := by
  rw [pairPoint_single, raw, pairValue_mk, eval₂Hom_monomial, eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm (∏ j, q j ^ k j)]

theorem pairPoint_surj (ψ : Tagged F →ₐ[ℂ] ℂ) :
    ∃ z q h b, pairPoint F z q h b = ψ := by
  let p : PairRing F →+* ℂ := ψ.toRingHom.comp singleZeroRingHom
  let a := p.comp (Ideal.Quotient.mk (relations F))
  let z := fun i => a (X i)
  let q := fun j => a (C (X j))
  let b := ψ (single 1 1)
  have he : a.comp C = eval q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [eval_C]
      exact ψ.commutes r
    · intro j
      rw [eval_X]
      rfl
  have ha : a = eval₂Hom (eval q) z := by
    apply MvPolynomial.ringHom_ext
    · intro v
      rw [eval₂Hom_C]
      exact DFunLike.congr_fun he v
    · intro i
      rw [eval₂Hom_X']
  have h : ∀ i, z (.inl i) * z (.inr i) = eval q (F i) := by
    intro i
    change a (X (.inl i)) * a (X (.inr i)) = _
    rw [← map_mul, ← he]
    exact congrArg p (mk_pair F i)
  have hv : pairValue F z q h = p := by
    apply RingHom.ext
    intro v
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [pairValue_mk, ← ha]
    rfl
  refine ⟨z, q, h, b, AlgHom.ext fun v => ?_⟩
  induction v using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single m v =>
    rw [pairPoint_single, hv]
    change ψ (single 0 v) * ψ (single 1 1) ^ m = ψ (single m v)
    rw [← map_pow, ← map_mul, single_pow, single_mul_single, one_pow, mul_one,
      smul_eq_mul, mul_one, zero_add]

theorem continuous_pairPoint [Fintype ι] {T : Type} [TopologicalSpace T]
    (z : T → (ι ⊕ ι) → ℂ) (q : T → Fin (n+1) → ℂ)
    (h : ∀ x i, z x (.inl i) * z x (.inr i) = eval (q x) (F i))
    (b : T → ℂ) (hz : Continuous z) (hq : Continuous q) (hb : Continuous b)
    (f : Tagged F) : Continuous (fun x => pairPoint F (z x) (q x) (h x) (b x) f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; exact continuous_const
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | single m v =>
    induction v using pair_raw_induction F with
    | add u v hu hv => simp only [single_add, map_add]; exact hu.add hv
    | term e k a =>
      simp only [← smul_single, map_smul, pairPoint_raw]
      fun_prop

end Cutting.Degeneration

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Recovering a divisibility condition from polynomial values

When a section on U × 𝔸¹ is written with a common denominator, evaluation
at every scalar shows that its numerator takes values in a principal ideal
of Γ(U). We need the same divisibility for its individual coefficients.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- Apply a linear functional to all coefficients. Evaluation at a scalar
commutes with this operation even though the functional need not be multiplicative. -/
private theorem apply_functional (L : B →ₗ[K] K) (p : B[X]) :
    ∃ q : K[X], (∀ i, q.coeff i = L (p.coeff i)) ∧
      ∀ c : K, q.eval c = L (p.eval (algebraMap K B c)) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨u, hu, hu'⟩ := hf
    obtain ⟨v, hv, hv'⟩ := hg
    refine ⟨u + v, ?_, ?_⟩
    · intro i
      rw [coeff_add, coeff_add, hu, hv, map_add]
    · intro c
      rw [eval_add, eval_add, hu', hv', map_add]
  | monomial n b =>
    refine ⟨monomial n (L b), ?_, ?_⟩
    · intro i
      simp only [coeff_monomial, Finsupp.single_apply]
      split <;> simp
    · intro c
      rw [eval_monomial, eval_monomial, ← map_pow, mul_comm b, ← Algebra.smul_def,
        map_smul, smul_eq_mul, mul_comm]

variable (K) [Infinite K]

theorem coeff_mem_of_eval_mem (D : Submodule K B) (p : B[X])
    (h : ∀ c : K, p.eval (algebraMap K B c) ∈ D) (i : ℕ) :
    p.coeff i ∈ D := by
  by_contra hi
  have hn : D.mkQ (p.coeff i) ≠ 0 := by
    rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hn
  obtain ⟨q, hc, he⟩ := apply_functional (f.comp D.mkQ) p
  have hq : q = 0 := by
    apply Polynomial.funext
    intro c
    rw [he, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero D).mpr (h c), map_zero, eval_zero]
  exact hf ((hc i).symm.trans (by rw [hq, coeff_zero]))

/-- Divisibility by a constant can be tested on all scalar fibres. -/
theorem C_dvd_of_dvd_eval (r : B) (p : B[X])
    (h : ∀ c : K, r ∣ p.eval (algebraMap K B c)) : C r ∣ p := by
  rw [C_dvd_iff_dvd_coeff]
  let D := LinearMap.range (LinearMap.mulLeft K r)
  have hd : ∀ b : B, b ∈ D ↔ r ∣ b := by
    intro b
    exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
  intro i
  exact (hd _).mp (coeff_mem_of_eval_mem K D p (fun c => (hd _).mpr (h c)) i)

end Cutting.Hypertoric

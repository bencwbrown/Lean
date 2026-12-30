module

public import Cutting.Hypertoric.CutMonomials
public import Cutting.Hypertoric.HighDegree

/-!
# A uniform bound for the cut charts (Part II, Theorem 5.6(i))

Every chart monomial has a power clearing the denominator. In high joint
degree, every monomial is divisible by such a power. Linearity then gives
the same divisibility for all joint semi-invariants in that degree.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d : ℕ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J

theorem cutMono_dvd_high_degree (b : CutExponent ι) (a : (Q)[X])
    (hcharts : ∀ n : ℕ, 0 < n → ∀ e, CutGrade iota lam d n e →
      ∃ N : ℕ, cutMono J b ∣ cutMono J e ^ N * a) :
    ∃ H : ℕ, ∀ n : ℕ, H ≤ n → ∀ p, p ∈ jointSpace J iota lam d n →
      cutMono J b ∣ p * a := by
  have hexp (e : CutExponent ι) : ∃ N : ℕ, ∀ r : ℕ, 0 < r → CutGrade iota lam d r e →
      cutMono J b ∣ cutMono J e ^ N * a := by
    by_cases he : ∃ r : ℕ, 0 < r ∧ CutGrade iota lam d r e
    · obtain ⟨r, hr, he⟩ := he
      obtain ⟨N, hN⟩ := hcharts r hr e he
      exact ⟨N, fun _ _ _ => hN⟩
    · exact ⟨0, fun r hr h => (he ⟨r, hr, h⟩).elim⟩
  choose N hN using hexp
  obtain ⟨H, hH⟩ := exists_high_degree_bound (CutGrade iota lam d) CutGrade.sub N
  refine ⟨H, ?_⟩
  intro n hn p hp
  unfold jointSpace at hp
  induction hp using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨e, he, rfl⟩ := hm
    obtain ⟨r, hr, f, hf, hle⟩ := hH n hn e he
    have hdiv := cutMono_dvd J hle
    rw [cutMono_smul] at hdiv
    exact (hN f r hr hf).trans (mul_dvd_mul_right hdiv a)
  | zero => rw [zero_mul]; exact dvd_zero _
  | add _ _ _ _ hp hq => rw [add_mul]; exact dvd_add hp hq
  | smul c _ _ hp =>
    obtain ⟨q, hq⟩ := hp
    exact ⟨c • q, by rw [smul_mul_assoc, hq, mul_smul_comm]⟩

end Cutting.Hypertoric

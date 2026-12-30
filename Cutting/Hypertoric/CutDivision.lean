module

public import Cutting.Hypertoric.CutPieces
public import Cutting.Hypertoric.CutHighDegree

/-!
# Removing a chart denominator in Part II, Theorem 5.6(i)

If a section is regular on every chart, each of its pieces is too.
Multiplying by that piece divided by the chart denominator preserves
polynomiality in sufficiently high degree and raises the degree by one.
Iteration supplies a single denominator for every power, so divisibility
on individual pieces gives divisibility on the entire section.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]

section Pieces

variable (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d : ℕ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J

/-- Selecting one auxiliary exponent and one full weight preserves joint degree. -/
theorem cutPiece_mem_jointSpace (j : ℕ) (u : ι → ℤ) {n : ℕ} {p : (Q)[X]}
    (hp : p ∈ jointSpace J iota lam d n) :
    cutPiece J j u p ∈ jointSpace J iota lam d n := by
  unfold jointSpace at hp
  induction hp using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨e, he, rfl⟩ := hm
    rw [cutPiece, cutMono, coeff_monomial_apply]
    split
    · next hj =>
      subst j
      rw [weightProjector_monomial]
      split
      · exact Submodule.subset_span ⟨e, he, rfl⟩
      · rw [map_zero]
        exact Submodule.zero_mem _
    · rw [map_zero, map_zero]
      exact Submodule.zero_mem _
  | zero =>
    rw [cutPiece, coeff_zero, map_zero, map_zero]
    exact Submodule.zero_mem _
  | add _ _ _ _ ha hb =>
    rw [cutPiece, coeff_add, map_add, map_add]
    exact Submodule.add_mem _ ha hb
  | smul c _ _ ha =>
    rw [cutPiece, AddMonoidAlgebra.coeff_smul_apply, map_smul, ← smul_monomial]
    exact Submodule.smul_mem _ c ha

end Pieces

variable {ρ : Type*} [Fintype ρ] {n : ℕ} {g : ρ → ι →₀ K}
  (hg : LinearIndependent K g) (hdim : Fintype.card ι = Fintype.card ρ + n)

local notation "J" => momentIdeal g
local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)

variable [hprime : (extendedIdeal (momentIdeal g)).IsPrime]
  (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d : ℕ)

local notation "W" => jointSpace (momentIdeal g) iota lam d

include hg hdim hprime in
/-- A fraction of joint degree one that is regular on every positive-degree
monomial chart has no denominator in the polynomial ring of the product. -/
theorem cutMono_dvd_of_charts {r : ℕ} {b : CutExponent ι} (hr : 0 < r)
    (hb : CutGrade iota lam d r b) (hb0 : cutMono J b ≠ 0)
    {a : (Q)[X]} (ha : a ∈ W (r + 1))
    (hcharts : ∀ m : ℕ, 0 < m → ∀ e, CutGrade iota lam d m e →
      ∃ N : ℕ, cutMono J b ∣ cutMono J e ^ N * a)
    (hmul : ∀ {m l : ℕ} {p q : (Q)[X]}, p ∈ W m → q ∈ W l → p * q ∈ W (m + l))
    (hcancel : ∀ {l : ℕ} {p : (Q)[X]}, cutMono J b * p ∈ W (r + l) → p ∈ W l) :
    cutMono J b ∣ a := by
  apply cutMono_dvd_of_pieces J b a
  intro j u
  apply cutMono_dvd_piece_of_powers hg hdim b j u a hb0
  refine powers_dvd_of_high_degree (fun m p => p ∈ W m) ?_ hmul hr ?_
    (cutPiece_mem_jointSpace J iota lam d j u ha) hcancel ?_
  · exact Submodule.subset_span ⟨0, cutGrade_zero iota lam d, cutMono_zero J⟩
  · exact Submodule.subset_span ⟨b, hb, rfl⟩
  · apply cutMono_dvd_high_degree J iota lam d b (cutPiece J j u a)
    intro m hm e he
    obtain ⟨N, hN⟩ := hcharts m hm e he
    refine ⟨N, ?_⟩
    rw [← cutMono_smul] at hN ⊢
    exact cutMono_dvd_mul_piece J b _ j u a hN

end Cutting.Hypertoric

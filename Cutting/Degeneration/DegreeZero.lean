module

public import Cutting.Degeneration.Degrees

/-!
# Degree zero of the ray algebra

The zero label represents the unit. Under the incomparability hypothesis
there are no other labels at degree zero. Extracting the coefficient of
the zero tag extends this observation from monomials to arbitrary sums.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric MvPolynomial

variable {ι M R : Type} [Fintype ι] [AddCommGroup M] [CommRing R] {n : ℕ}
  (F : ι → Coeff R n) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

/-- The completed exponent and the two minimal exponents all vanish at the origin. -/
theorem term_zero : term F L lam d 0 = 1 := by
  have hk : exps (complete (0 : ι → ℤ) 0 (0 : Fin n → ℕ)) = 0 := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [complete]
    · simp
  have he : minimalExp (0 : ι → ℤ) = 0 := by ext (i | i) <;> rfl
  change entry F L lam d 0 0 0 = AddMonoidAlgebra.single 0 1
  have hw : labelWeight L lam 0 0 = 0 := by simp [labelWeight]
  simp [entry, hw, word, hk, p, he, monomial_zero']

variable (hF : ∀ i, (F i).IsHomogeneous 1)
  (hb : ∀ x y, (∀ i, (lam + L x) i ≤ (lam + L y) i) → x = y)

include hF hb in
/-- Even for an inhomogeneous ray element the constant coefficient is scalar. -/
theorem ray_coeff_zero {x : Tagged F} (hx : x ∈ raySpan F L lam d) :
    ∃ r : R, x.coeff 0 = r • (1 : PairRing F) := by
  rw [raySpan_eq F L lam d hF] at hx
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨r + s, by rw [add_smul, ← hr, ← hs]; rfl⟩
  | smul a _ _ hx =>
    obtain ⟨r, hr⟩ := hx
    exact ⟨a * r, by rw [mul_smul, ← hr]; rfl⟩
  | mem _ hk =>
    obtain ⟨a, rfl⟩ := hk
    by_cases hm : a.val.1.toNat = 0
    · have ha := ((mem_labelCone L lam d a.val).mp a.property).1
      have he : a = 0 := Subtype.ext (degree_zero_label L lam d hb a (by omega))
      exact ⟨1, by rw [he, term_zero]; simp⟩
    · refine ⟨0, ?_⟩
      rw [zero_smul, term, entry, AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne (Ne.symm hm)

include hb in
/-- The degree-zero part of the actual subalgebra is precisely the scalar image. -/
theorem ray_degree_zero_iff (x : ray F L lam d hF) :
    (∃ v : PairRing F, x.val = AddMonoidAlgebra.single 0 v) ↔
      ∃ r : R, x = algebraMap R (ray F L lam d hF) r := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := ray_coeff_zero F L lam d hF hb (x := x.val) x.property
    rw [hv, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hr
    refine ⟨r, Subtype.ext ?_⟩
    change x.val = AddMonoidAlgebra.single 0 (algebraMap R (PairRing F) r)
    rw [hv, hr, Algebra.algebraMap_eq_smul_one]
  · rintro ⟨r, rfl⟩
    exact ⟨algebraMap R (PairRing F) r, rfl⟩

end Cutting.Degeneration

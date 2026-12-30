module

public import Cutting.Degeneration.RadialProduct
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-! # Homogeneous coordinates for the last reduction -/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Hopf

/-- The first entry is the radial coordinate, the remaining entries are U and y. -/
abbrev V (κ : Type*) := ℂ × (κ → ℂ)

variable {κ : Type*} [Fintype κ]

/-- Hermitian pairing, conjugate linear in the first variable. -/
def herm (z w : V κ) : ℂ :=
  star z.1 * w.1 + ∑ i, star (z.2 i) * w.2 i

/-- Squared Euclidean length, independent of the norm on the product type. -/
def sq (z : V κ) : ℝ :=
  Complex.normSq z.1 + ∑ i, Complex.normSq (z.2 i)

end Cutting.Degeneration.Hopf

/-!
## The Euclidean moment and the standard symplectic form

Write both in terms of the Hermitian pairing so that the tangent
condition and the pairing on the circle level use the same convention.
-/

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

@[simp] theorem sq_zero : sq (0 : V κ) = 0 := by simp [sq]

theorem sq_smul (a : ℂ) (z : V κ) : sq (a • z) = Complex.normSq a * sq z := by
  simp [sq, mul_add, Finset.mul_sum]

theorem sq_pos {z : V κ} (hz : z ≠ 0) : 0 < sq z := by
  have h₁ := Complex.normSq_nonneg z.1
  have h₂ := fun (i : κ) (_ : i ∈ Finset.univ) => Complex.normSq_nonneg (z.2 i)
  refine lt_of_le_of_ne (add_nonneg h₁ (Finset.sum_nonneg h₂)) (fun h => hz ?_)
  obtain ⟨h₃, h₄⟩ := (add_eq_zero_iff_of_nonneg h₁ (Finset.sum_nonneg h₂)).mp h.symm
  exact Prod.ext (Complex.normSq_eq_zero.mp h₃) (funext fun i =>
    Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg h₂).mp h₄ i (Finset.mem_univ _)))

theorem sq_contDiff : ContDiff ℝ ∞ (sq (κ := κ)) := by
  unfold sq
  refine (normSq_contDiff.comp contDiff_fst).add ?_
  exact ContDiff.sum fun i _ => normSq_contDiff.comp ((contDiff_apply ℝ (fun _ => ℂ) i).comp contDiff_snd)

theorem sq_continuous : Continuous (sq (κ := κ)) := sq_contDiff.continuous

theorem herm_self (z : V κ) : herm z z = (sq z : ℂ) := by
  simp only [herm, sq, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem herm_star (z w : V κ) : star (herm z w) = herm w z := by
  simp only [herm, star_add, star_mul, star_star, star_sum]

theorem herm_add_left (z w u : V κ) : herm (z + w) u = herm z u + herm w u := by
  simp [herm, add_mul, Finset.sum_add_distrib]
  ring

theorem herm_add_right (z w u : V κ) : herm z (w + u) = herm z w + herm z u := by
  simp [herm, mul_add, Finset.sum_add_distrib]
  ring

theorem herm_smul_left (a : ℂ) (z w : V κ) :
    herm (a • z) w = star a * herm z w := by
  simp [herm, mul_add, Finset.mul_sum, mul_left_comm, mul_comm]

theorem herm_smul_right (a : ℂ) (z w : V κ) :
    herm z (a • w) = a * herm z w := by
  simp [herm, mul_add, Finset.mul_sum, mul_assoc, mul_comm]

theorem cuttingMoment_standard (z : V κ) : cuttingMoment κ coordMoment z = sq z / 2 := by
  simp only [cuttingMoment, coordMoment, sq, add_div, Finset.sum_div]


end Cutting.Degeneration.Hopf

/-!
## The differential of the sphere equation

The real and imaginary parts of the Hermitian pairing determine the
tangent condition and the ambient symplectic pairing respectively.
-/

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

/-- On the product of the standard planes the symplectic form is the
imaginary part of the Hermitian pairing, divided by the angular period. -/
theorem productPlaneForm_standard (z u v : V κ) :
    productPlaneForm κ standardForm z ![u, v] = (herm u v).im / (2 * Real.pi) := by
  have hi (a b : ℂ) : (star a * b).im = planeDet a b := by
    simp [planeDet, sub_eq_add_neg]
  simp only [productPlaneForm, add_apply,
    sum_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    standardForm_apply, Function.comp_apply, ContinuousLinearMap.comp_apply, herm, Complex.add_im,
    Complex.im_sum, hi, div_eq_inv_mul, mul_add, Finset.mul_sum]
  rfl

/-- Evaluate the derivative in the ambient real vector space. -/
theorem sq_fderiv (z u : V κ) :
    fderiv ℝ (sq (κ := κ)) z u = 2 * (herm z u).re := by
  have hd := coordMoment_contDiff.differentiable (by simp)
  let P : V κ →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ _ _
  let Q (i : κ) : V κ →L[ℝ] ℂ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have hP := (hd (P z)).hasFDerivAt.comp z P.hasFDerivAt
  have hQ (i : κ) := (hd (Q i z)).hasFDerivAt.comp z (Q i).hasFDerivAt
  have h := (hP.add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hQ i)).const_mul (2 : ℝ)
  have he : sq (κ := κ) = fun x => 2 * (coordMoment (P x) + ∑ i, coordMoment (Q i x)) := by
    funext x
    change sq x = 2 * (cuttingMoment κ coordMoment x)
    rw [cuttingMoment_standard]
    ring
  rw [he]
  erw [h.fderiv]
  change 2 * ((fderiv ℝ coordMoment (P z)) (P u) +
    (∑ i, (fderiv ℝ coordMoment (Q i z)).comp (Q i)) u) = _
  simp only [sum_apply, ContinuousLinearMap.comp_apply, coordMoment_fderiv,
    herm, Complex.add_re, Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add]
  rfl

end Cutting.Degeneration.Hopf

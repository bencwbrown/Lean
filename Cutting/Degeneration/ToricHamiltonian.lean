module

public import Cutting.Degeneration.ToricCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Hamiltonian calculation in homogeneous coordinates

The moment is the squared modulus of one entry normalised by the
squared length of the homogeneous vector. Differentiating the product
with that length makes the correction from the line direction explicit.
It is the same correction that appears in the Fubini–Study form.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

theorem weight_smooth (r : ℝ) (j : κ) {z : V κ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (weight r j) z := by
  have hp : ContDiff ℝ ∞ (fun p : V κ => p.2 j) :=
    (contDiff_apply ℝ (fun _ => ℂ) j).comp contDiff_snd
  exact (contDiffAt_const.mul (normSq_contDiff.comp hp).contDiffAt).div
    sq_contDiff.contDiffAt (sq_pos hz).ne'

theorem weight_fderiv (r : ℝ) (j : κ) {z : V κ} (hz : z ≠ 0) (u : V κ) :
    sq z * fderiv ℝ (weight r j) z u =
      (2 * r) * planeDot (z.2 j) (u.2 j) - weight r j z * (2 * (herm z u).re) := by
  let P : V κ →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
  have he : sq * weight r j =ᶠ[𝓝 z] (fun p => 2 * r * coordMoment (P p)) := by
    filter_upwards [sq_continuous.continuousAt.eventually_ne (sq_pos hz).ne'] with p hp
    change sq p * (r * Complex.normSq (p.2 j) / sq p) = 2 * r * (Complex.normSq (p.2 j) / 2)
    field_simp
  have hl := (sq_contDiff.differentiable (by simp) z).hasFDerivAt.mul
    ((weight_smooth r j hz).differentiableAt (by simp)).hasFDerivAt
  have hr := (((coordMoment_contDiff.differentiable (by simp) (P z)).hasFDerivAt.comp z
    P.hasFDerivAt).const_mul (2 * r)).congr_of_eventuallyEq he
  have h := DFunLike.congr_fun (hl.unique hr) u
  change sq z * fderiv ℝ (weight r j) z u + weight r j z * fderiv ℝ sq z u =
    (2 * r) * fderiv ℝ coordMoment (z.2 j) (u.2 j) at h
  rw [coordMoment_fderiv, sq_fderiv] at h
  exact eq_sub_of_add_eq h

omit [Fintype κ] in
private theorem planeDot_spin (i j : κ) (z : V κ) :
    planeDot (z.2 i) ((spin j z).2 i) = 0 := by
  by_cases h : i = j <;> simp [planeDot, spin, h]
  ring

private theorem herm_spin (j : κ) (z u : V κ) :
    herm (spin j z) u = star ((2 * Real.pi : ℂ) * Complex.I * z.2 j) * u.2 j := by
  rw [herm, Finset.sum_eq_single j]
  · simp [spin]
  · intro k _ hk
    simp [spin, hk]
  · simp

private theorem herm_spin_im (j : κ) (z u : V κ) :
    (herm (spin j z) u).im = -(2 * Real.pi) * planeDot (z.2 j) (u.2 j) := by
  rw [herm_spin]
  simp [planeDot]
  ring

private theorem herm_spin_self (j : κ) (z : V κ) :
    (herm (spin j z) z).re = 0 ∧
    (herm (spin j z) z).im = -(2 * Real.pi) * Complex.normSq (z.2 j) := by
  constructor
  · rw [herm_spin]
    simp
    ring
  · rw [herm_spin_im]
    rfl

/-- The period-one generator has contraction equal to minus the
differential of its moment. No homogeneous coordinate is singled out
as nonzero in this identity. -/
theorem spin_hamiltonian (r : ℝ) (j : κ) {z : V κ} (hz : z ≠ 0) (u : V κ) :
    r * fs z (spin j z) u = - fderiv ℝ (weight r j) z u := by
  have hs := (sq_pos hz).ne'
  have hπ := Real.pi_ne_zero
  apply mul_left_cancel₀ hs
  rw [mul_neg, weight_fderiv r j hz u, fs_formula hz, Complex.sub_im,
    herm_spin_im, Complex.mul_im, Complex.div_ofReal_re, (herm_spin_self j z).1,
    (herm_spin_self j z).2, mul_zero, add_zero, weight]
  field_simp
  ring

/-- The lifted generating vectors pair to zero, including over all
the faces of the simplex. -/
theorem spin_commutes (i j : κ) {z : V κ} (hz : z ≠ 0) :
    fs z (spin i z) (spin j z) = 0 := by
  have hd : fderiv ℝ (weight 1 i) z (spin j z) = 0 := by
    apply mul_left_cancel₀ (sq_pos hz).ne'
    rw [weight_fderiv 1 i hz, planeDot_spin, ← herm_star, Complex.star_def,
      Complex.conj_re, (herm_spin_self j z).1, mul_zero, mul_zero, mul_zero, sub_zero, mul_zero]
  simpa only [one_mul, hd, neg_zero] using spin_hamiltonian 1 i hz (spin j z)

end Cutting.Degeneration.Hopf

module

public import Cutting.Degeneration.TaggedMoment
public import Cutting.Degeneration.ImplicitZero
import Cutting.Degeneration.RadialJacobian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Ring

/-!
# Smooth balancing by positive real torus parameters

A zero derivative of the moment equations in the scaling direction u
forces the weighted sum of squares of the coordinate rates to vanish.
If the active weights span, u vanishes. The implicit function theorem
then chooses the balancing parameters smoothly near the original point.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff

namespace Cutting.Degeneration

variable {I J : Type} [Fintype I] [Fintype J]

private def balanceRate (W : J → Option I → ℤ) (u : J → ℝ) (i : I) : ℝ :=
  ∑ j, u j * (W j (some i) : ℝ)

private def scaledMoment (W : J → Option I → ℤ)
    (p : (Option I → ℂ) × (J → ℝ)) (j : J) : ℝ :=
  (W j none : ℝ) + ∑ i : I, (W j (some i) : ℝ) *
    (Complex.normSq ((Real.exp (balanceRate W p.2 i) : ℂ) * p.1 (some i)) / 2)

private theorem scaledMoment_smooth (W : J → Option I → ℤ) :
    ContDiff ℝ ∞ (scaledMoment W) := by
  apply contDiff_pi.mpr
  intro j
  unfold scaledMoment
  refine contDiff_const.add (ContDiff.sum fun i _ => contDiff_const.mul ?_)
  refine (normSq_contDiff.comp ?_).div_const _
  refine ContDiff.mul ?_ (by fun_prop)
  have hd : ContDiff ℝ ∞ (fun p : (Option I → ℂ) × (J → ℝ) => balanceRate W p.2 i) := by
    unfold balanceRate
    fun_prop
  exact Complex.ofRealCLM.contDiff.comp hd.exp

private theorem scaledMoment_zero (W : J → Option I → ℤ) (x : Option I → ℂ)
    (hb : Balanced W x) : scaledMoment W (x,0) = 0 := by
  funext j
  simpa [scaledMoment,balanceRate,Fintype.sum_option,mass] using hb j

private theorem scaledMoment_derivative (W : J → Option I → ℤ)
    (x : Option I → ℂ) (u : J → ℝ) (j : J) :
    HasDerivAt (fun s : ℝ => scaledMoment W (x,s • u) j)
      (∑ i : I, (W j (some i) : ℝ) * (balanceRate W u i * Complex.normSq (x (some i)))) 0 := by
  have hs (s : ℝ) (i : I) : balanceRate W (s • u) i = s * balanceRate W u i := by
    simp only [balanceRate,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  simp only [scaledMoment,hs,map_mul,Complex.normSq_ofReal]
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  have he := ((hasDerivAt_id' (0 : ℝ)).mul_const (balanceRate W u i)).exp
  have hd := ((he.mul he).mul_const (Complex.normSq (x (some i)))).div_const 2
  simp only [zero_mul,Real.exp_zero,one_mul,mul_one] at hd
  apply hd.congr_deriv
  ring

private theorem scaledMoment_kernel (W : J → Option I → ℤ) (x : Option I → ℂ)
    (u : J → ℝ) (hu : HasDerivAt (fun s : ℝ => scaledMoment W (x,s • u)) 0 0) :
    ∀ i : I, x (some i) ≠ 0 → balanceRate W u i = 0 := by
  have hz (j : J) : ∑ i : I, (W j (some i) : ℝ) *
      (balanceRate W u i * Complex.normSq (x (some i))) = 0 :=
    (scaledMoment_derivative W x u j).unique (hasDerivAt_pi.mp hu j)
  have he : ∑ i : I, (balanceRate W u i)^2 * Complex.normSq (x (some i)) = 0 := by
    have hh : ∑ j, u j * (∑ i : I, (W j (some i) : ℝ) *
        (balanceRate W u i * Complex.normSq (x (some i)))) = 0 := by simp [hz]
    simp only [Finset.mul_sum] at hh
    rw [Finset.sum_comm] at hh
    rw [← hh]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq,mul_assoc]
    conv_lhs => lhs; unfold balanceRate
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  intro i hi
  have h : (balanceRate W u i)^2 * Complex.normSq (x (some i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (sq_nonneg (balanceRate W u i))
        (Complex.normSq_nonneg (x (some i))))).mp he i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_right (Complex.normSq_pos.mpr hi).ne')

theorem local_rebalance (W : J → Option I → ℤ) (x : Option I → ℂ)
    (hb : Balanced W x)
    (hfree : ∀ u : J → ℝ, (∀ i : I, x (some i) ≠ 0 →
      ∑ j, u j * (W j (some i) : ℝ) = 0) → u = 0) :
    ∃ a : (Option I → ℂ) → J → ℝ, a x = 0 ∧ ContDiffAt ℝ ∞ a x ∧
      ∀ᶠ y in 𝓝 x, Balanced W (fun i => (Real.exp (∑ j, a y j * (W j i : ℝ)) : ℂ) * y i) := by
  obtain ⟨a,ha,hs,he⟩ := smooth_zero_section (scaledMoment W) (scaledMoment_smooth W)
    x (scaledMoment_zero W x hb) (fun u hu => hfree u (scaledMoment_kernel W x u hu))
  refine ⟨a,ha,hs,?_⟩
  filter_upwards [he] with y hy
  intro j
  simpa only [Fintype.sum_option,mass,mul_one,scaledMoment,balanceRate,Pi.zero_apply]
    using congrFun hy j

end Cutting.Degeneration

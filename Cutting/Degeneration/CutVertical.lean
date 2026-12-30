module

public import Cutting.Degeneration.AffineBalances
public import Cutting.Degeneration.CutOrbit
public import Cutting.Degeneration.HorizontalMoments
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Vanishing of the ambient pairing with the compact gauge directions

Varying the balance in its affine space does not change the projection
onto the Lie algebra dual of the compact kernel. The corresponding
vertical terms therefore pair to zero even between residual levels.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology Set
namespace Cutting.Degeneration.Transport

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {ι σ κ : Type} [Fintype ι] [Fintype σ] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {d t : ℝ} {x : V}
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {W : σ → ι → ℤ}

omit [Fintype κ] in
private theorem affine_annihilator (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (b : V → ι → ℝ) (hb : DifferentiableAt ℝ b x) (ha : ∀ y, b y ∈ affineBalances U lam)
    (r : ι → ℝ) (hr : ∀ j, ∑ i, (W j i : ℝ) * r i = 0) (u : V) :
    ∑ i, r i * fderiv ℝ b x u i = 0 := by
  have he (y : V) : ∑ i, r i * (b y i - (lam i : ℝ)) = 0 := by
    obtain ⟨w,hw'⟩ := ha y
    rw [← hw']
    simp only [add_sub_cancel_right,hw,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [show ∀ i, r i * (w j * (W j i : ℝ)) = w j * ((W j i : ℝ) * r i) by intro; ring]
    rw [← Finset.mul_sum,hr,mul_zero]
  have hi := hasFDerivAt_pi'.mp hb.hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hi i).sub_const (lam i : ℝ)).const_mul (r i)
  have h := hs.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
    (Eventually.of_forall he))
  have hu := DFunLike.congr_fun h u
  rw [sum_apply] at hu
  exact hu

def gaugeVelocity (a : Ambient ι κ) (r : ι → ℝ) (c : ℝ) :=
  weightVelocity a (fun i => Complex.I * (r i : ℂ)) (Complex.I * (c : ℂ)) (Complex.I * (c : ℂ))

theorem cut_vertical (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (p : V → cutLocus L (affineBalances U lam) d t)
    (hp : DifferentiableAt ℝ (fun y => (p y).val) x)
    (r : ι → ℝ) (hr : ∀ j, ∑ i, (W j i : ℝ) * r i = 0) (c : ℝ) (u : V) :
    flatForm ι κ ![fderiv ℝ (fun y => (p y).val) x u, gaugeVelocity (p x).val r c] = 0 := by
  let a := fun y => (p y).val
  have hd : ContDiff ℝ ∞ (balance (ι := ι) (κ := κ)) := by
    have hc := coordMoment_contDiff
    refine contDiff_pi.mpr fun i => ?_
    unfold balance
    exact (hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))
  have hb := hd.differentiable (by simp) (a x)
  have h₁ := affine_annihilator hw (balance ∘ a) (hb.comp x hp) (fun y => (p y).property.2) r hr u
  rw [fderiv_comp x hb hp] at h₁
  have ha := amount_smooth.differentiable (by simp) (a x)
  have he : amount ∘ a = fun _ => d := funext fun y => (p y).property.1.1.2.2
  have h₂ := DFunLike.congr_fun (fderiv_comp x ha hp).symm u
  rw [he,fderiv_const_apply] at h₂
  change fderiv ℝ amount (a x) (fderiv ℝ a x u) = 0 at h₂
  change ∑ i, r i * fderiv ℝ balance (a x) (fderiv ℝ a x u) i = 0 at h₁
  have h := flatForm_rotation (a x) (fderiv ℝ a x u) r c 0
  rw [h₁,h₂] at h
  simpa only [zero_mul,mul_zero,add_zero,zero_div,gaugeVelocity] using h

omit [Fintype σ] in
theorem cut_flat_swap (a b : Ambient ι κ) :
    flatForm ι κ ![a,b] = -flatForm ι κ ![b,a] := by
  have he (z w : ℂ) : planeDet z w = -planeDet w z := by unfold planeDet; ring
  rw [flatForm_apply,flatForm_apply,← neg_div]
  conv_lhs =>
    simp only [he a.1, he (a.2.1 _), he (a.2.2.1 _), he (a.2.2.2.1 _), he a.2.2.2.2,
      Finset.sum_neg_distrib]
  ring

omit [Fintype σ] in
theorem cut_flat_add (a b c : Ambient ι κ) :
    flatForm ι κ ![a,b+c] = flatForm ι κ ![a,b] + flatForm ι κ ![a,c] := by
  rw [cut_flat_swap]
  have h : flatForm ι κ ![b+c,a] = flatForm ι κ ![b,a] + flatForm ι κ ![c,a] :=
    (flatForm ι κ).toAlternatingMap.map_vecCons_add ![a] b c
  rw [h,cut_flat_swap b a,cut_flat_swap c a]
  ring

end Cutting.Degeneration.Transport

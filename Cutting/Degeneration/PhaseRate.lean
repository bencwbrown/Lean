module

public import Cutting.Degeneration.HorizontalMoments
public import Cutting.Degeneration.ResidualPhases
import Mathlib.Tactic.FieldSimp

/-!
# Differentiating the relations of a varying phase

The imaginary part of the logarithmic derivative is additive under
multiplication. It therefore turns every kernel relation for phases
into the corresponding linear relation on angular velocities.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology Set
namespace Cutting.Degeneration.Transport

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


def phaseRate (f : V → ℂ) (x u : V) : ℝ := (fderiv ℝ f x u / f x).im

variable {f g : V → ℂ} {x : V}

theorem phaseRate_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf₀ : f x ≠ 0) (hg₀ : g x ≠ 0) (u : V) :
    phaseRate (fun y => f y * g y) x u = phaseRate f x u + phaseRate g x u := by
  unfold phaseRate
  rw [← Complex.add_im, fderiv_fun_mul hf hg]
  change ((f x * fderiv ℝ g x u + g x * fderiv ℝ f x u) / (f x * g x)).im = _
  congr 1
  field_simp
  ring

theorem phaseRate_div (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf₀ : f x ≠ 0) (hg₀ : g x ≠ 0) (u : V) :
    phaseRate (fun y => f y / g y) x u = phaseRate f x u - phaseRate g x u := by
  have he : (fun y => f y / g y * g y) =ᶠ[𝓝 x] f := by
    filter_upwards [hg.continuousAt.eventually_ne hg₀] with y hy
    exact div_mul_cancel₀ _ hy
  have hd : DifferentiableAt ℝ (fun y => f y / g y) x := by
    simp only [div_eq_mul_inv]
    exact hf.mul (hg.inv hg₀)
  rw [eq_sub_iff_add_eq,← phaseRate_mul hd hg (div_ne_zero hf₀ hg₀) hg₀]
  unfold phaseRate
  rw [he.fderiv_eq,he.self_of_nhds]

theorem phaseRate_one (x u : V) : phaseRate (fun _ => 1) x u = 0 := by
  simp [phaseRate]

private theorem phaseRate_pow (hf : DifferentiableAt ℝ f x) (hf₀ : f x ≠ 0)
    (m : ℕ) (u : V) : phaseRate (fun y => f y ^ m) x u = m * phaseRate f x u := by
  induction m with
  | zero => simp [phaseRate_one]
  | succ m ih =>
    simp only [pow_succ]
    rw [phaseRate_mul (f := fun y => f y ^ m) (hf.pow m) hf (pow_ne_zero m hf₀) hf₀,ih]
    push_cast
    ring

private theorem phaseRate_zpow (hf : DifferentiableAt ℝ f x) (hf₀ : f x ≠ 0)
    (m : ℤ) (u : V) :
    DifferentiableAt ℝ (fun y => f y ^ m) x ∧
      phaseRate (fun y => f y ^ m) x u = m * phaseRate f x u := by
  cases m with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast,zpow_natCast,Int.cast_natCast]
    exact ⟨hf.pow m,phaseRate_pow hf hf₀ m u⟩
  | negSucc m =>
    simp only [zpow_negSucc, ← one_div]
    have h1 : DifferentiableAt ℝ (fun _ : V => (1 : ℂ)) x := differentiableAt_const 1
    constructor
    · simp only [one_div]
      exact (hf.pow (m+1)).inv (pow_ne_zero _ hf₀)
    rw [phaseRate_div (g := fun y => f y ^ (m+1)) h1 (hf.pow (m+1)) one_ne_zero (pow_ne_zero _ hf₀),
      phaseRate_one,phaseRate_pow hf hf₀]
    simp
    ring

private theorem phaseRate_prod {ι : Type*} (F : ι → V → ℂ) (a : ι → ℤ)
    (h : ∀ i, DifferentiableAt ℝ (F i) x) (hz : ∀ i, F i x ≠ 0)
    (u : V) (s : Finset ι) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ s, F i y ^ a i) x ∧
      phaseRate (fun y => ∏ i ∈ s, F i y ^ a i) x u =
        ∑ i ∈ s, (a i : ℝ) * phaseRate (F i) x u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phaseRate_one]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    obtain ⟨hd,he⟩ := phaseRate_zpow (h i) (hz i) (a i) u
    refine ⟨hd.mul ih.1,?_⟩
    have hn : ∏ j ∈ s, F j x ^ a j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hz j)
    rw [phaseRate_mul hd ih.1 (zpow_ne_zero _ (hz i)) hn,he,ih.2]

theorem phaseRate_ker {ι σ : Type*} [Fintype ι]
    (W : σ → ι → ℤ) (r : V → ι → Circle)
    (hr : ∀ i, DifferentiableAt ℝ (fun y => (r y i : ℂ)) x)
    (hk : ∀ y, r y ∈ (phaseMap W).ker) (u : V) (j : σ) :
    ∑ i, (W j i : ℝ) * phaseRate (fun y => (r y i : ℂ)) x u = 0 := by
  have he : (fun y => ∏ i, (r y i : ℂ) ^ W j i) = fun _ => (1 : ℂ) := by
    funext y
    have h := congrArg Circle.coeHom (congrFun (show phaseMap W (r y) = 1 from hk y) j)
    rw [phaseMap_apply,Pi.one_apply,map_prod,map_one] at h
    change (∏ i, ↑(r y i ^ W j i : Circle) : ℂ) = 1 at h
    simpa only [Circle.coe_zpow] using h
  rw [← (phaseRate_prod (fun i y => (r y i : ℂ)) (W j) hr
    (fun _ => Circle.coe_ne_zero _) u Finset.univ).2,he,phaseRate_one]

theorem phaseRate_deriv (hf : DifferentiableAt ℝ f x)
    (h : ∀ y, Complex.normSq (f y) = 1) (u : V) :
    fderiv ℝ f x u = Complex.I * (phaseRate f x u : ℂ) * f x := by
  have hn : f x ≠ 0 := fun he => by simpa [he] using h x
  have hd := (((coordMoment_contDiff.differentiable (by simp)) _).hasFDerivAt.comp x hf.hasFDerivAt)
  have hc : coordMoment ∘ f = fun _ => (1 : ℝ) / 2 := by
    funext y
    simp [coordMoment,h]
  have ha := DFunLike.congr_fun hd.fderiv.symm u
  rw [hc] at ha
  simp only [fderiv_fun_const] at ha
  change fderiv ℝ coordMoment (f x) (fderiv ℝ f x u) = 0 at ha
  rw [coordMoment_dot] at ha
  have hzero : (fderiv ℝ f x u / f x).re = 0 := by
    rw [Complex.div_re,h,div_one]
    simpa [dot,Complex.star_def,mul_comm] using ha
  apply (div_eq_iff hn).mp
  apply Complex.ext
  · simp [hzero]
  · simp [phaseRate]

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.HopfAtlas
public import Cutting.Degeneration.HopfHermitian
public import Cutting.Degeneration.HopfOrbit
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Fubini–Study pairing in homogeneous coordinates

Remove the component along the complex line. This makes both independence
of the representative and positivity transparent. The coefficient 1/π
gives the period-one normalisation. The sphere calculation below determines
the scale for the reduction.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

/-- Orthogonal projection away from the line through z. -/
def horizontal (z u : V κ) : V κ :=
  u + (-(herm z u / (sq z : ℂ))) • z

/-- Fubini–Study on lifts of two projective tangent vectors at [z]. -/
def fs (z u v : V κ) : ℝ :=
  (herm (horizontal z u) (horizontal z v)).im / (Real.pi * sq z)

theorem herm_horizontal {z : V κ} (hz : z ≠ 0) (u : V κ) :
    herm z (horizontal z u) = 0 := by
  have hs : (sq z : ℂ) ≠ 0 := by exact_mod_cast (sq_pos hz).ne'
  rw [horizontal, herm_add_right, herm_smul_right, herm_self, neg_mul, div_mul_cancel₀ _ hs]
  exact add_neg_cancel _

theorem herm_horizontal_horizontal {z : V κ} (hz : z ≠ 0) (u v : V κ) :
    herm (horizontal z u) (horizontal z v) =
      herm u v - herm z v / (sq z : ℂ) * herm u z := by
  rw [horizontal, herm_add_left, herm_smul_left, herm_horizontal hz, mul_zero, add_zero,
    horizontal, herm_add_right, herm_smul_right, neg_mul, sub_eq_add_neg]

/-- The usual homogeneous formula, in particular on z = (1,w). -/
theorem fs_formula {z : V κ} (hz : z ≠ 0) (u v : V κ) :
    fs z u v =
      (herm u v - herm z v / (sq z : ℂ) * herm u z).im / (Real.pi * sq z) := by
  rw [fs, herm_horizontal_horizontal hz]

theorem horizontal_smul (z : V κ) (a : ℂ) (u : V κ) :
    horizontal z (a • u) = a • horizontal z u := by
  rw [horizontal, horizontal, herm_smul_right, smul_add, smul_smul, mul_div_assoc, mul_neg]

/-- Simultaneous change of representative and of tangent lift. The
extra multiple of z is the derivative of the change of representative. -/
theorem horizontal_change {z : V κ} (hz : z ≠ 0) {a : ℂ} (ha : a ≠ 0)
    (u : V κ) (b : ℂ) :
    horizontal (a • z) (a • u + b • z) = a • horizontal z u := by
  have hq : (sq z : ℂ) ≠ 0 := by exact_mod_cast (sq_pos hz).ne'
  have hsa : star a ≠ 0 := star_ne_zero.mpr ha
  have hn : (sq (a • z) : ℂ) = star a * (a * (sq z : ℂ)) := by
    rw [← herm_self, herm_smul_left, herm_smul_right, herm_self]
  rw [horizontal, horizontal, herm_smul_left, herm_add_right, herm_smul_right,
    herm_smul_right, herm_self, hn, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
  congr 2
  field_simp
  ring

theorem fs_change {z : V κ} (hz : z ≠ 0) {a : ℂ} (ha : a ≠ 0)
    (u v : V κ) (b c : ℂ) :
    fs (a • z) (a • u + b • z) (a • v + c • z) = fs z u v := by
  have hn : star a * a = (Complex.normSq a : ℂ) := by
    exact Complex.normSq_eq_conj_mul_self.symm
  have hq := (Complex.normSq_pos.mpr ha).ne'
  rw [fs, fs, horizontal_change hz ha, horizontal_change hz ha,
    herm_smul_left, herm_smul_right, ← mul_assoc, hn, Complex.im_ofReal_mul, sq_smul]
  rw [mul_left_comm Real.pi, mul_div_mul_left _ _ hq]

theorem fs_positive {z : V κ} (hz : z ≠ 0) {u : V κ} (hu : horizontal z u ≠ 0) :
    0 < fs z u (Complex.I • u) := by
  rw [fs, horizontal_smul, herm_smul_right, herm_self, Complex.I_mul_im, Complex.ofReal_re]
  exact div_pos (sq_pos hu) (mul_pos Real.pi_pos (sq_pos hz))

end Cutting.Degeneration.Hopf

/-!
## Restriction of the ambient two-form

We use smooth local sections of the quotient. Pulling back a constant
form along any of them gives a smooth closed field of alternating maps.
-/

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pullback of the period-one standard form along a parametrisation. -/
def flatPullback (f : E → V κ) (x : E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  (productPlaneForm κ standardForm (f x)).compContinuousLinearMap (fderiv ℝ f x)

theorem flatPullback_apply (f : E → V κ) (x u v : E) :
    flatPullback f x ![u, v] =
      productPlaneForm κ standardForm (f x) ![fderiv ℝ f x u, fderiv ℝ f x v] := by
  rw [flatPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem flatPullback_smooth {f : E → V κ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (flatPullback f) := by
  let Ω := productPlaneForm κ standardForm (0 : V κ)
  have he : ContDiff ℝ ∞ (ContinuousAlternatingMap.compContinuousLinearMapCLM :
      (E →L[ℝ] V κ) → (V κ [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)) := by
    rw [← contDiffOn_univ]
    exact (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  exact (he.comp (hf.fderiv_right (by simp))).clm_apply (contDiff_const (c := Ω))

theorem flatPullback_closed {f : E → V κ} (hf : ContDiff ℝ ∞ f) :
    extDeriv (flatPullback f) = 0 := by
  let Ω := productPlaneForm κ standardForm (0 : V κ)
  funext x
  have hd : extDeriv (fun _ : V κ => Ω) (f x) = 0 := by
    apply ContinuousAlternatingMap.ext
    intro u
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  exact (extDeriv_pullback («ω» := fun _ : V κ => Ω) (f := f) (x := x)
    (differentiableAt_const _) hf.contDiffAt (by simp)).trans (by rw [hd]; exact ContinuousAlternatingMap.ext fun _ => rfl)

end Cutting.Degeneration.Hopf

/-!
## Smooth local sections of the Hopf map and the Fubini–Study form

The local section of a chart is the unique sphere representative
with the chosen coordinate real and positive. The sphere at moment
one gives the form on each chart. The homogeneous formula identifies
it with Fubini–Study independently of this choice of section.
-/

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

/-- On tangent vectors to the sphere the correction to the Hermitian
pairing is real. The ambient standard form thus descends with factor r. -/
theorem sphere_pairing {r : ℝ} (hr : 0 < r) {z : V κ} (hz : sq z = 2 * r)
    {u v : V κ} (hu : (herm z u).re = 0) (hv : (herm z v).re = 0) :
    productPlaneForm κ standardForm z ![u, v] = r * fs z u v := by
  have hne : z ≠ 0 := by
    rintro rfl
    rw [sq_zero] at hz
    exact (mul_pos zero_lt_two hr).ne hz
  have hc : (herm z v / (sq z : ℂ) * herm u z).im = 0 := by
    rw [← herm_star z u, Complex.star_def, Complex.mul_im, Complex.conj_re, hu,
      Complex.div_ofReal_re, hv]
    simp
  rw [productPlaneForm_standard, fs_formula hne, Complex.sub_im, hc, sub_zero, hz]
  rw [show Real.pi * (2 * r) = r * (2 * Real.pi) by ring, ← mul_div_assoc,
    mul_div_mul_left _ _ hr.ne']

variable {r : ℝ}

/-- Positive real rescaling of the affine representative. -/
def sphereSection (r : ℝ) (i : Option κ) (w : κ → ℂ) : V κ :=
  sphereScale r (chartLift i w) • chartLift i w

theorem sphereSection_level (hr : 0 < r) (i : Option κ) (w : κ → ℂ) :
    sq (sphereSection r i w) = 2 * r :=
  (normalizeLevel hr ⟨chartLift i w, chartLift_ne_zero i w⟩).property

theorem sphereSection_smooth (hr : 0 < r) (i : Option κ) :
    ContDiff ℝ ∞ (sphereSection r i) := by
  refine contDiff_iff_contDiffAt.mpr fun w => ?_
  exact ((sphereScale_contDiffAt hr (chartLift_ne_zero i w)).comp w
    (chartLift_contDiff i).contDiffAt).smul (chartLift_contDiff i).contDiffAt

theorem sphereSection_projects (hr : 0 < r) (i : Option κ) (w : κ → ℂ) :
    hopfHomeo κ hr (orbitMk (⟨sphereSection r i w, sphereSection_level hr i w⟩ :
      level κ r)) = chartPoint i w :=
  hopfProjection_normalizeLevel hr ⟨chartLift i w, chartLift_ne_zero i w⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiating the level equation puts every velocity of the
parametrisation in the tangent hyperplane. -/
theorem level_tangent {f : E → V κ} {x : E} (hf : DifferentiableAt ℝ f x)
    (h : ∀ y, sq (f y) = 2 * r) (u : E) :
    (herm (f x) (fderiv ℝ f x u)).re = 0 := by
  have eq : sq ∘ f = fun _ => 2 * r := funext h
  have he := fderiv_comp x (sq_contDiff.differentiable (by simp) (f x)) hf
  rw [eq, fderiv_const_apply] at he
  have ht : fderiv ℝ sq (f x) (fderiv ℝ f x u) = 0 := DFunLike.congr_fun he.symm u
  rw [sq_fderiv] at ht
  exact (mul_eq_zero.mp ht).resolve_left two_ne_zero

/-- A differentiable change of homogeneous representative preserves the pairing. -/
theorem fs_rescale {f : E → V κ} {a : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x)
    (hf₀ : f x ≠ 0) (ha₀ : a x ≠ 0) (u v : E) :
    fs ((a • f) x) (fderiv ℝ (a • f) x u) (fderiv ℝ (a • f) x v) =
      fs (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  rw [fderiv_smul ha hf]
  exact fs_change hf₀ ha₀ _ _ (fderiv ℝ a x u) (fderiv ℝ a x v)

theorem sphereSection_pullback (hr : 0 < r) (i : Option κ) (w u v : κ → ℂ) :
    flatPullback (sphereSection r i) w ![u, v] =
      r * fs (chartLift i w) (fderiv ℝ (chartLift i) w u) (fderiv ℝ (chartLift i) w v) := by
  have hd := (sphereSection_smooth hr i).differentiable (by simp) w
  have ht := level_tangent hd (sphereSection_level hr i)
  rw [flatPullback_apply, sphere_pairing hr (sphereSection_level hr i w) (ht u) (ht v)]
  have hz := chartLift_ne_zero i w
  have hf := (chartLift_contDiff i).differentiable (by simp) w
  exact congrArg (r * ·) (fs_rescale hf
    (((sphereScale_contDiffAt hr hz).differentiableAt (by simp)).comp w hf)
    hz (sphereScale_ne_zero hr hz) u v)

/-- Local real two-form for the normalisation with projective line area one. -/
def fsChart (i : Option κ) := flatPullback (sphereSection 1 i)

theorem fsChart_apply (i : Option κ) (w u v : κ → ℂ) :
    fsChart i w ![u, v] =
      fs (chartLift i w) (fderiv ℝ (chartLift i) w u) (fderiv ℝ (chartLift i) w v) := by
  rw [fsChart, sphereSection_pullback zero_lt_one, one_mul]

theorem fsChart_smooth (i : Option κ) :
    ContDiff ℝ ∞ (fsChart i) :=
  flatPullback_smooth (sphereSection_smooth zero_lt_one i)

theorem fsChart_closed (i : Option κ) :
    extDeriv (fsChart i) = 0 :=
  flatPullback_closed (sphereSection_smooth zero_lt_one i)

end Cutting.Degeneration.Hopf

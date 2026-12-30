module

public import Cutting.Degeneration.CutPullback
public import Cutting.Degeneration.RegularCut
public import Cutting.Degeneration.ChartTangent
import Mathlib.Tactic.FinCases

/-!
# A closed two-form on plots of the regular quotient

For a projection π, compute the pullback on a plot using any local
lift to the moment level. All assertions concern regular plots that
admit such a lift. Differentiability suffices for independence, so
a lift smooth at one point controls the germ of the two-form there.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ σ Q : Type} [Fintype ι] [Fintype κ] [Fintype σ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {E : Set (ι → ℝ)} {d t : ℝ}
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {W : σ → ι → ℤ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}

def liftForm (p : V → cutLocus L E d t) (x : V) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  (flatForm ι κ).compContinuousLinearMap (fderiv ℝ (fun y => (p y).val) x)

theorem liftForm_apply (p : V → cutLocus L E d t) (x u v : V) :
    liftForm p x ![u,v] = flatForm ι κ
      ![fderiv ℝ (fun y => (p y).val) x u,fderiv ℝ (fun y => (p y).val) x v] := by
  unfold liftForm
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [Fintype σ] in
theorem twoForm_ext {α η : V [⋀^Fin 2]→L[ℝ] ℝ} (h : ∀ u v : V, α ![u,v] = η ![u,v]) :
    α = η := by
  apply ContinuousAlternatingMap.ext
  intro b
  have he : b = ![b 0,b 1] := by funext i; fin_cases i <;> rfl
  rw [he,h]

def HasDifferentiableLift (π : cutLocus L E d t → Q) (f : V → Q)
    (x : V) (p : V → cutLocus L E d t) : Prop :=
  DifferentiableAt ℝ (fun y => (p y).val) x ∧ ∀ᶠ y in 𝓝 x, π (p y) = f y

/-- Pullback on the parameter space. The default outside liftable
plots plays no part in any of the form identities. -/
def quotientForm (π : cutLocus L E d t → Q) (f : V → Q) (x : V) : V [⋀^Fin 2]→L[ℝ] ℝ := by
  classical
  exact if h : ∃ p, HasDifferentiableLift π f x p then liftForm h.choose x else 0

variable (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
  {π : cutLocus L (affineBalances U lam) d t → Q}
  (hπ : ∀ a b, π a = π b → cutMk (phaseMap W).ker a = cutMk (phaseMap W).ker b)
  {f : V → Q} {p : V → cutLocus L (affineBalances U lam) d t}

include hw hπ

theorem quotientForm_eq (hr : RegularLevel (balance (p x).val) d)
    (hp : DifferentiableAt ℝ (fun y => (p y).val) x)
    (he : ∀ᶠ y in 𝓝 x, π (p y) = f y) : quotientForm π f x = liftForm p x := by
  classical
  have h : ∃ q, HasDifferentiableLift π f x q := ⟨p,hp,he⟩
  unfold quotientForm
  rw [dite_eq_left h]
  obtain ⟨hq,hq'⟩ := h.choose_spec
  symm
  apply twoForm_ext
  intro u v
  rw [liftForm_apply,liftForm_apply]
  refine cut_pullback_eq hw p h.choose hr hp hq ?_ u v
  filter_upwards [he,hq'] with y hy hy'
  exact hπ _ _ (hy.trans hy'.symm)

theorem quotientForm_germ (hr : RegularLevel (balance (p x).val) d)
    (hp : ContDiffAt ℝ ∞ (fun y => (p y).val) x)
    (he : ∀ᶠ y in 𝓝 x, π (p y) = f y) : quotientForm π f =ᶠ[𝓝 x] liftForm p := by
  have hc : ContinuousAt p x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hp.continuousAt
  have ha : ∀ᶠ y in 𝓝 x, RegularLevel (balance (p y).val) d :=
    ((continuous_cutMk (phaseMap W).ker).continuousAt.comp hc).eventually
      ((isOpen_regularCut L (affineBalances U lam) d t (phaseMap W).ker).mem_nhds
        (show cutMk (phaseMap W).ker (p x) ∈ regularCut L (affineBalances U lam) d t
          (phaseMap W).ker from hr))
  have hd : ContDiffAt ℝ 1 (fun y => (p y).val) x := hp.of_le (by simp)
  filter_upwards [ha,hd.eventually (by simp),he.eventually_nhds] with y hy hy' hye
  exact quotientForm_eq hw hπ (p := p) hy (hy'.differentiableAt (by simp)) hye

theorem quotientForm_closed (hr : RegularLevel (balance (p x).val) d)
    (hp : ContDiffAt ℝ ∞ (fun y => (p y).val) x)
    (he : ∀ᶠ y in 𝓝 x, π (p y) = f y) :
    ContDiffAt ℝ ∞ (quotientForm π f) x ∧ extDeriv (quotientForm π f) x = 0 := by
  have h := quotientForm_germ hw hπ hr hp he
  exact ⟨(smooth_form_pullback (flatForm ι κ) hp).congr_of_eventuallyEq h,
    h.extDeriv_eq.trans (closed_form_pullback _ hp)⟩

end Cutting.Degeneration.Transport

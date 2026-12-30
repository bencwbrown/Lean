module

public import Cutting.Degeneration.QuotientForm

/-!
# Changing the parameters of a regular plot

A differentiable germ through the parameter point pulls back the
chosen local lift. Independence of the lift then gives naturality
of the reduced two-form, including for maps of deficient rank.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology Set
namespace Cutting.Degeneration.Transport

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {x : V} {z : T} {ψ : T → V}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {L : Axis κ →L[ℂ] (ι → ℂ)} {E : Set (ι → ℝ)} {d t : ℝ}

theorem liftForm_comp {p : V → cutLocus L E d t}
    (hp : DifferentiableAt ℝ (fun y => (p y).val) x)
    (hψ : DifferentiableAt ℝ ψ z) (hx : ψ z = x) :
    liftForm (p ∘ ψ) z = (liftForm p x).compContinuousLinearMap (fderiv ℝ ψ z) := by
  subst x
  unfold liftForm
  have h : (fun y => ((p ∘ ψ) y).val) = (fun y => (p y).val) ∘ ψ := rfl
  rw [h,fderiv_comp z hp hψ]
  apply ContinuousAlternatingMap.ext
  intro b
  rfl

variable {σ Q : Type} [Fintype σ]
  {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {W : σ → ι → ℤ}
  {π : cutLocus L (affineBalances U lam) d t → Q}
  {f : V → Q} {p : V → cutLocus L (affineBalances U lam) d t}

theorem quotientForm_comp (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (hπ : ∀ a b, π a = π b → cutMk (phaseMap W).ker a = cutMk (phaseMap W).ker b)
    (hr : RegularLevel (balance (p x).val) d)
    (hp : DifferentiableAt ℝ (fun y => (p y).val) x)
    (he : ∀ᶠ y in 𝓝 x, π (p y) = f y)
    (hψ : DifferentiableAt ℝ ψ z) (hx : ψ z = x) :
    quotientForm π (f ∘ ψ) z =
      (quotientForm π f x).compContinuousLinearMap (fderiv ℝ ψ z) := by
  subst x
  have hm : ∀ᶠ y in 𝓝 z, π ((p ∘ ψ) y) = (f ∘ ψ) y := hψ.continuousAt.eventually he
  rw [quotientForm_eq hw hπ hr hp he,
    quotientForm_eq hw hπ (p := p ∘ ψ) (f := f ∘ ψ) (x := z) hr (hp.comp z hψ) hm]
  exact liftForm_comp hp hψ rfl

end Cutting.Degeneration.Transport

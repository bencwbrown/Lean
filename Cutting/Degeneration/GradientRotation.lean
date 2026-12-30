module

public import Cutting.Degeneration.UnitaryChart
public import Cutting.Degeneration.GradientHamiltonian

/-!
# Equivariance of the gradient–Hamiltonian field

Differentiate the chart identity and use unitarity in the ambient
coordinates. The differential of Re τ is fixed by the rotations, so
uniqueness of its metric dual gives equivariance of the gradient.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {r : ι → ℂ} {c e : ℂ}

theorem chartTangent_rotate (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (hr : ∀ i, Complex.normSq (r i) = 1) (hc : Complex.normSq c = 1) (e : ℂ)
    {b : Model ι κ} (hb : b ∈ domain ι κ) (u : Model ι κ) :
    chartTangent L ℓ (rotateModel κ ℓ r c e b) (rotateModel κ ℓ r c e u) =
      rotateAmbient κ r c e (chartTangent L ℓ b u) := by
  have hw := ((writeChart_smooth L ℓ hb).restrict_scalars ℝ).differentiableAt (by simp)
  have hu := ((writeChart_smooth L ℓ (rotateModel_mem ℓ hr hc e hb)).restrict_scalars ℝ
    ).differentiableAt (by simp)
  have ha := hu.hasFDerivAt.comp b (rotateModel κ ℓ r c e).hasFDerivAt
  have hd := (rotateAmbient κ r c e).hasFDerivAt.comp b hw.hasFDerivAt
  have hs : writeChart L ℓ ∘ rotateModel κ ℓ r c e =
      rotateAmbient κ r c e ∘ writeChart L ℓ := funext (writeChart_rotate L ℓ hr hc e)
  rw [hs] at ha
  exact DFunLike.congr_fun (ha.unique hd) u

theorem inducedMetric_rotate (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (hr : ∀ i, Complex.normSq (r i) = 1) (hc : Complex.normSq c = 1)
    (he : Complex.normSq e = 1) {b : Model ι κ} (hb : b ∈ domain ι κ) (u v : Model ι κ) :
    inducedMetric L ℓ (rotateModel κ ℓ r c e b)
      (rotateModel κ ℓ r c e u) (rotateModel κ ℓ r c e v) = inducedMetric L ℓ b u v := by
  rw [inducedMetric_apply, chartTangent_rotate L ℓ hr hc e hb, chartTangent_rotate L ℓ hr hc e hb,
    flatMetric_rotate hr hc he, inducedMetric_apply]

theorem gradRe_rotate (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hr : ∀ i, Complex.normSq (r i) = 1) (hc : Complex.normSq c = 1)
    (he : Complex.normSq e = 1) {b : Model ι κ} (hb : b ∈ domain ι κ) :
    gradRe L ℓ (rotateModel κ ℓ r c e b) = rotateModel κ ℓ r c e (gradRe L ℓ b) := by
  symm
  apply gradRe_unique hL ℓ (rotateModel_mem ℓ hr hc e hb)
  intro v
  obtain ⟨u, rfl⟩ := rotateModel_surjective κ ℓ hr hc he v
  rw [inducedMetric_rotate L ℓ hr hc he hb, gradRe_pair hL ℓ hb]
  rfl

theorem gradSq_rotate (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hr : ∀ i, Complex.normSq (r i) = 1) (hc : Complex.normSq c = 1)
    (he : Complex.normSq e = 1) {b : Model ι κ} (hb : b ∈ domain ι κ) :
    gradSq L ℓ (rotateModel κ ℓ r c e b) = gradSq L ℓ b := by
  unfold gradSq
  rw [gradRe_rotate hL ℓ hr hc he hb, inducedMetric_rotate L ℓ hr hc he hb]

theorem gradientHamiltonian_rotate (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hr : ∀ i, Complex.normSq (r i) = 1) (hc : Complex.normSq c = 1)
    (he : Complex.normSq e = 1) {b : Model ι κ} (hb : b ∈ domain ι κ) :
    gradientHamiltonian L ℓ (rotateModel κ ℓ r c e b) =
      rotateModel κ ℓ r c e (gradientHamiltonian L ℓ b) := by
  unfold gradientHamiltonian fieldFactor
  rw [gradSq_rotate hL ℓ hr hc he hb, gradRe_rotate hL ℓ hr hc he hb, map_smul]

/-- Equivariance in the metric coordinates, including points over zero. -/
theorem gradientHamiltonian_ambient_rotate (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hr : ∀ i, Complex.normSq (r i) = 1) (hc : Complex.normSq c = 1)
    (he : Complex.normSq e = 1) {b : Model ι κ} (hb : b ∈ domain ι κ) :
    chartTangent L ℓ (rotateModel κ ℓ r c e b)
        (gradientHamiltonian L ℓ (rotateModel κ ℓ r c e b)) =
      rotateAmbient κ r c e (chartTangent L ℓ b (gradientHamiltonian L ℓ b)) := by
  rw [gradientHamiltonian_rotate hL ℓ hr hc he hb, chartTangent_rotate L ℓ hr hc e hb]

end Cutting.Degeneration.Transport

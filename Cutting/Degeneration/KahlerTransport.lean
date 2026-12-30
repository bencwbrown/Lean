module

public import Cutting.Degeneration.RegularLocus
public import Cutting.Degeneration.TransportRotation

/-!
# The Kähler metric and transport in Theorem 3.1

These statements are upstairs, in the coordinates of the family
carrying the flat metric. They give the induced Kähler structure, the
normalised field, and its reversible transport on every regular joint
level. They do not assert preservation of the fibre forms by the flow.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {b : Model ι κ}

variable {d : ℝ}

/-- Chart formulation with the integrable complex structure of the
open domain in Model. The normalisation is part of the statement. -/
structure InducedKahlerAt (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (b : Model ι κ) : Prop where
  metricSmooth : ContDiffAt ℝ ∞ (inducedMetric L ℓ) b
  metricLength : ∀ u, inducedMetric L ℓ b u u =
    ambientLength (chartTangent L ℓ b u) ^ 2 / (2 * Real.pi)
  symmetric : ∀ u v, inducedMetric L ℓ b u v = inducedMetric L ℓ b v u
  positive : ∀ u, u ≠ 0 → 0 < inducedMetric L ℓ b u u
  hermitian : ∀ u v,
    inducedMetric L ℓ b (Complex.I • u) (Complex.I • v) = inducedMetric L ℓ b u v
  compatible : ∀ u v, inducedForm L ℓ b ![u,v] = inducedMetric L ℓ b (Complex.I • u) v
  formSmooth : ContDiffAt ℝ ∞ (inducedForm L ℓ) b
  closed : extDeriv (inducedForm L ℓ) b = 0
  nondegenerate : ∀ u, (∀ v, inducedForm L ℓ b ![u,v] = 0) → u = 0

theorem inducedKahler (hL : Function.Injective L) (ℓ : ι → ℝ) (hb : b ∈ domain ι κ) :
    InducedKahlerAt L ℓ b where
  metricSmooth := inducedMetric_smooth L ℓ hb
  metricLength := inducedMetric_self L ℓ b
  symmetric := inducedMetric_symm L ℓ b
  positive := inducedMetric_pos hL ℓ hb
  hermitian := inducedMetric_I L ℓ hb
  compatible := inducedForm_eq_metric L ℓ hb
  formSmooth := inducedForm_smooth L ℓ hb
  closed := inducedForm_closed L ℓ hb
  nondegenerate := inducedForm_nondegenerate hL ℓ hb

/-- The field is evaluated in the ambient coordinates, with tangent
directions defined by curves in the family. -/
structure GradientHamiltonianAt (L : Axis κ →L[ℂ] (ι → ℂ)) (a : Ambient ι κ) : Prop where
  gradient : IsFamilyGradient L a (familyGradient L a)
  positive : 0 < familyGradSq L a
  smooth : ContDiffWithinAt ℝ ∞ (familyField L) (family L) a
  tangent : FamilyVelocity L a (familyField L a)
  parameter : (familyField L a).1 = -1
  contraction : ∀ X, FamilyVelocity L a X →
    flatForm ι κ ![familyField L a,X] = -(familyGradSq L a)⁻¹ * X.1.im
  moments : fderiv ℝ balance a (familyField L a) = 0 ∧
    fderiv ℝ amount a (familyField L a) = 0 ∧
    fderiv ℝ coordMoment a.2.2.2.2 (familyField L a).2.2.2.2 = 0

theorem gradientHamiltonianAt (hL : Function.Injective L) {a : Ambient ι κ}
    (ha : a ∈ pairedLocus L) : GradientHamiltonianAt L a where
  gradient := familyGradient_spec hL ha
  positive := familyGradSq_pos hL ha
  smooth := familyField_smooth hL ha
  tangent := familyField_tangent hL ha
  parameter := familyField_parameter hL ha
  contraction _ := familyField_form hL ha
  moments := familyField_moments hL ha

/-- Transport on the whole regular joint level, including both endpoint
fibres. Both the forward map and its inverse are realised by integral
curves of the same autonomous field, for times 1 and −1 respectively. -/
theorem regularGradientTransport (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    (∀ b ∈ domain ι κ, InducedKahlerAt L ℓ b) ∧
    (∀ a ∈ joint L ℓ d, GradientHamiltonianAt L a) ∧
    ∃ c : levelAt L ℓ d 1 ≃ₜ levelAt L ℓ d 0,
      (∀ a, FieldTransport L ℓ 1 a.val (c a).val) ∧
      (∀ a, FieldTransport L ℓ (-1) a.val (c.symm a).val) ∧
      (∀ a, coordMoment (c a).val.2.2.2.2 = coordMoment a.val.2.2.2.2) ∧
      ∀ {r : ι → ℂ} {γ e : ℂ} (hr : ∀ i, Complex.normSq (r i) = 1)
        (hγ : Complex.normSq γ = 1) (he : Complex.normSq e = 1) (a : levelAt L ℓ d 1),
        c (rotateLevel hr hγ he a) = rotateLevel hr hγ he (c a) := by
  have h₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact ⟨fun _ hb => inducedKahler hL ℓ hb,
    fun _ ha => gradientHamiltonianAt hL (joint_paired h ha),
    regularEndpoint hL h, regularEndpoint_spec hL h, regularEndpoint_symm_spec hL h,
    regularTransport_aux hL h h₁ h₀, fun hr hγ he => regularTransport_rotate hL h h₁ h₀ hr hγ he⟩

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.FamilyGradient
public import Cutting.Degeneration.GradientRotation
public import Cutting.Degeneration.HorizontalMoments
import Mathlib.Topology.Order.Compact

/-!
# Identities for the field in the metric coordinates

The normalisation gives parameter velocity −1 and symplectic
orthogonality to the vertical directions. In particular the field
preserves the moments. Its squared speed in the induced metric is
the reciprocal of the squared gradient length.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {b : Model ι κ}

variable {a : Ambient ι κ} {d : ℝ}

theorem joint_paired (h : RegularLevel ℓ d) {a : Ambient ι κ}
    (ha : a ∈ joint L ℓ d) : a ∈ pairedLocus L :=
  patch_subset_paired L ℓ (joint_subset_patch h ha)

theorem familyField_tangent (hL : Function.Injective L) (ha : a ∈ pairedLocus L) :
    FamilyVelocity L a (familyField L a) := by
  obtain ⟨ℓ,b,hb,rfl⟩ := paired_chart hL ha
  exact (familyVelocity_iff hL ℓ hb _).mpr ⟨_, (familyField_chart hL ℓ hb).symm⟩

theorem familyField_parameter (hL : Function.Injective L) (ha : a ∈ pairedLocus L) :
    (familyField L a).1 = -1 := by
  obtain ⟨ℓ,b,hb,rfl⟩ := paired_chart hL ha
  rw [familyField_chart hL ℓ hb, chartTangent_parameter L ℓ hb,
    gradientHamiltonian_parameter hL ℓ hb]

theorem familyField_form (hL : Function.Injective L) (ha : a ∈ pairedLocus L)
    {X : Ambient ι κ} (hX : FamilyVelocity L a X) :
    flatForm ι κ ![familyField L a, X] = -(familyGradSq L a)⁻¹ * X.1.im := by
  obtain ⟨ℓ,b,hb,rfl⟩ := paired_chart hL ha
  obtain ⟨u,rfl⟩ := (familyVelocity_iff hL ℓ hb X).mp hX
  rw [familyField_chart hL ℓ hb, familyGradSq_chart hL ℓ hb, chartTangent_parameter L ℓ hb,
    ← inducedForm_apply, gradientHamiltonian_form hL ℓ hb]
  rfl

theorem familyField_length (hL : Function.Injective L) (ha : a ∈ pairedLocus L) :
    flatMetric ι κ (familyField L a) (familyField L a) = (familyGradSq L a)⁻¹ := by
  obtain ⟨ℓ,b,hb,rfl⟩ := paired_chart hL ha
  rw [familyField_chart hL ℓ hb, familyGradSq_chart hL ℓ hb]
  exact gradientHamiltonian_length hL ℓ hb

theorem gradientHamiltonian_horizontal (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (w : Model ι κ) (hw : w.1 = 0) :
    flatForm ι κ ![chartTangent L ℓ b (gradientHamiltonian L ℓ b),
      chartTangent L ℓ b w] = 0 := by
  rw [← inducedForm_apply, gradientHamiltonian_form hL ℓ hb, hw, Complex.zero_im, mul_zero]

theorem familyField_moments (hL : Function.Injective L) (ha : a ∈ pairedLocus L) :
    fderiv ℝ balance a (familyField L a) = 0 ∧ fderiv ℝ amount a (familyField L a) = 0 ∧
    fderiv ℝ coordMoment a.2.2.2.2 (familyField L a).2.2.2.2 = 0 := by
  obtain ⟨ℓ,b,hb,rfl⟩ := paired_chart hL ha
  rw [familyField_chart hL ℓ hb]
  exact horizontal_moments L ℓ hb _ (gradientHamiltonian_horizontal hL ℓ hb)

theorem familyField_equivariant (hL : Function.Injective L) (ha : a ∈ pairedLocus L)
    {r : ι → ℂ} {c e : ℂ} (hr : ∀ i, Complex.normSq (r i) = 1)
    (hc : Complex.normSq c = 1) (he : Complex.normSq e = 1) :
    familyField L (rotateAmbient κ r c e a) = rotateAmbient κ r c e (familyField L a) := by
  obtain ⟨ℓ,b,hb,rfl⟩ := paired_chart hL ha
  rw [← writeChart_rotate L ℓ hr hc e, familyField_chart hL ℓ (rotateModel_mem ℓ hr hc e hb),
    familyField_chart hL ℓ hb, gradientHamiltonian_ambient_rotate hL ℓ hr hc he hb]

/-- A single lower bound for the squared gradient and the corresponding
upper bound for the squared speed, for this fixed regular value. -/
theorem regular_field_bounds (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    ∃ m : ℝ, 0 < m ∧ ∀ a ∈ segment L ℓ d, m ≤ familyGradSq L a ∧
      flatMetric ι κ (familyField L a) (familyField L a) ≤ m⁻¹ := by
  have hs : segment L ℓ d ⊆ family L := fun _ ha => ha.1.1
  have hc : ContinuousOn (familyGradSq L) (segment L ℓ d) := fun _ ha =>
    (familyGradSq_smooth hL (joint_paired h ha.1)).continuousWithinAt.mono hs
  obtain ⟨p, _, hp⟩ := joint_section L h
  have hn : (segment L ℓ d).Nonempty :=
    ⟨p 0, (hp 0).1, 0, ⟨le_rfl, zero_le_one⟩, by rw [(hp 0).2, Complex.ofReal_zero]⟩
  obtain ⟨x,hx,hm⟩ := (segment_compact hL ℓ d).exists_isMinOn hn hc
  have hx' := familyGradSq_pos hL (joint_paired h hx.1)
  refine ⟨_, hx', fun a ha => ⟨hm ha, ?_⟩⟩
  rw [familyField_length hL (joint_paired h ha.1)]
  simpa only [one_div] using one_div_le_one_div_of_le hx' (hm ha)

end Cutting.Degeneration.Transport

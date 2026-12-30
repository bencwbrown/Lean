module

public import Cutting.Degeneration.FamilyVelocity
public import Cutting.Degeneration.GradientHamiltonian

/-!
# One gradient and one vector field in ambient coordinates

The gradient is characterised using velocities of curves in the family,
independently of which member of each pair we choose. On every sign
chart this characterisation has a unique solution. All assertions about
the resulting functions are made on the union of these open sets.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {b : Model ι κ}

open Filter Topology
variable {a X : Ambient ι κ}

/-- The portion of the family on which each pair has a nonzero entry. -/
def pairedLocus (L : Axis κ →L[ℂ] (ι → ℂ)) : Set (Ambient ι κ) :=
  {a | a ∈ family L ∧ ∀ i, a.2.1 i ≠ 0 ∨ a.2.2.1 i ≠ 0}

omit [Fintype ι] [Fintype κ] in
theorem patch_subset_paired (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) :
    patch L ℓ ⊆ pairedLocus L := by
  intro a ha
  refine ⟨ha.1, fun i => ?_⟩
  have hi := ha.2 i
  unfold chosen at hi
  split at hi
  · exact Or.inl hi
  · exact Or.inr hi

omit [Fintype κ] in
theorem paired_chart (hL : Function.Injective L) (ha : a ∈ pairedLocus L) :
    ∃ (ℓ : ι → ℝ) (b : Model ι κ), b ∈ domain ι κ ∧ writeChart L ℓ b = a := by
  obtain ⟨R, hR⟩ := decoder_exists hL
  let ℓ := fun i => if a.2.1 i = 0 then (-1 : ℝ) else 1
  have hg : a ∈ good ℓ := by
    intro i
    by_cases hi : a.2.1 i = 0
    · simpa [chosen, ℓ, hi] using (ha.2 i).resolve_left (not_not.mpr hi)
    · simp [chosen, ℓ, hi]
  exact ⟨ℓ, readChart R ℓ a, hg, write_read hR ⟨ha.1, hg⟩⟩

def IsFamilyGradient (L : Axis κ →L[ℂ] (ι → ℂ)) (a X : Ambient ι κ) : Prop :=
  FamilyVelocity L a X ∧ ∀ Y, FamilyVelocity L a Y → flatMetric ι κ X Y = Y.1.re

theorem isFamilyGradient_iff (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (X : Ambient ι κ) :
    IsFamilyGradient L (writeChart L ℓ b) X ↔
      X = chartTangent L ℓ b (gradRe L ℓ b) := by
  constructor
  · rintro ⟨hx, hp⟩
    obtain ⟨u, rfl⟩ := (familyVelocity_iff hL ℓ hb _).mp hx
    apply congrArg (chartTangent L ℓ b)
    apply gradRe_unique hL ℓ hb
    intro v
    rw [inducedMetric_apply, hp _ ((familyVelocity_iff hL ℓ hb _).mpr ⟨v, rfl⟩),
      chartTangent_parameter L ℓ hb]
  · rintro rfl
    refine ⟨(familyVelocity_iff hL ℓ hb _).mpr ⟨_, rfl⟩, ?_⟩
    intro Y hY
    obtain ⟨v, rfl⟩ := (familyVelocity_iff hL ℓ hb _).mp hY
    rw [chartTangent_parameter L ℓ hb, ← inducedMetric_apply, gradRe_pair hL ℓ hb]

theorem familyGradient_existsUnique (hL : Function.Injective L) (ha : a ∈ pairedLocus L) :
    ∃! X, IsFamilyGradient L a X := by
  obtain ⟨ℓ, b, hb, rfl⟩ := paired_chart hL ha
  exact ⟨_, (isFamilyGradient_iff hL ℓ hb _).mpr rfl, fun X => (isFamilyGradient_iff hL ℓ hb X).mp⟩

/-- Ambient representative of the gradient. Its value outside the
proved locus is immaterial. -/
def familyGradient (L : Axis κ →L[ℂ] (ι → ℂ)) (a : Ambient ι κ) : Ambient ι κ :=
  Classical.epsilon (IsFamilyGradient L a)

def familyGradSq (L : Axis κ →L[ℂ] (ι → ℂ)) (a : Ambient ι κ) : ℝ :=
  flatMetric ι κ (familyGradient L a) (familyGradient L a)

/-- The same field for every residual value and every choice of signs. -/
def familyField (L : Axis κ →L[ℂ] (ι → ℂ)) (a : Ambient ι κ) : Ambient ι κ :=
  (-(familyGradSq L a)⁻¹) • familyGradient L a

theorem familyGradient_spec (hL : Function.Injective L) (ha : a ∈ pairedLocus L) :
    IsFamilyGradient L a (familyGradient L a) :=
  Classical.epsilon_spec (familyGradient_existsUnique hL ha).exists

theorem familyGradient_chart (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) :
    familyGradient L (writeChart L ℓ b) = chartTangent L ℓ b (gradRe L ℓ b) :=
  (isFamilyGradient_iff hL ℓ hb _).mp
    (familyGradient_spec hL (patch_subset_paired L ℓ (write_maps L ℓ hb)))

theorem familyGradSq_chart (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : familyGradSq L (writeChart L ℓ b) = gradSq L ℓ b := by
  rw [familyGradSq, familyGradient_chart hL ℓ hb]
  rfl

theorem familyGradSq_pos (hL : Function.Injective L) (ha : a ∈ pairedLocus L) :
    0 < familyGradSq L a := by
  obtain ⟨ℓ, b, hb, rfl⟩ := paired_chart hL ha
  rw [familyGradSq_chart hL ℓ hb]
  exact gradSq_pos hL ℓ hb

theorem familyField_chart (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) :
    familyField L (writeChart L ℓ b) = chartTangent L ℓ b (gradientHamiltonian L ℓ b) := by
  rw [familyField, familyGradSq_chart hL ℓ hb, familyGradient_chart hL ℓ hb,
    gradientHamiltonian, map_smul]
  rfl

/-- Smoothness within the original family follows by locally extending
the chart formula to an ambient open set. -/
theorem familyGradient_smooth (hL : Function.Injective L) (ha : a ∈ pairedLocus L) :
    ContDiffWithinAt ℝ ∞ (familyGradient L) (family L) a := by
  obtain ⟨R, hR⟩ := decoder_exists hL
  obtain ⟨ℓ, b, hb, he⟩ := paired_chart hL ha
  have hd : readChart R ℓ a ∈ domain ι κ := by rw [← he, read_write hR ℓ hb]; exact hb
  have hg : a ∈ good ℓ := hd
  have hc := ((chartTangent_smooth L ℓ hd).clm_apply (gradRe_smooth hL ℓ hd)).comp a
    ((readChart_smooth R ℓ).restrict_scalars ℝ).contDiffAt
  refine hc.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ha.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((good_open ℓ).mem_nhds hg)] with x hx hx'
  have hd' : readChart R ℓ x ∈ domain ι κ := hx'
  exact (congrArg (familyGradient L) (write_read hR (ℓ := ℓ) ⟨hx, hx'⟩)).symm.trans
    (familyGradient_chart hL ℓ hd')

theorem familyGradSq_smooth (hL : Function.Injective L) (ha : a ∈ pairedLocus L) :
    ContDiffWithinAt ℝ ∞ (familyGradSq L) (family L) a := by
  have hg := familyGradient_smooth hL ha
  exact ((contDiffWithinAt_const (c := flatMetric ι κ)).clm_apply hg).clm_apply hg

theorem familyField_smooth (hL : Function.Injective L) (ha : a ∈ pairedLocus L) :
    ContDiffWithinAt ℝ ∞ (familyField L) (family L) a :=
  ((familyGradSq_smooth hL ha).inv (familyGradSq_pos hL ha).ne').neg.smul
    (familyGradient_smooth hL ha)

end Cutting.Degeneration.Transport

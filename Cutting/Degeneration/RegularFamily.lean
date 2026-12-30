module

public import Cutting.Degeneration.JointSubmersion
public import Cutting.Degeneration.TransportChart
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Smoothness and submersion over a regular residual value

This is the local input to the reversal argument of Theorem 3.1.
We distinguish the complex total space, where the gradient is defined,
from its real joint level, where the trajectories must stay. Neither
assertion needs a restriction on the parameter. Compactness and the
uniform differential estimate are stated over the closed real segment.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open scoped Manifold
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ}

/-- Euclidean length in the actual metric coordinates (τ,z,w,U,y).
The redundant graph variables q and v contribute nothing. -/
def ambientLength (a : Ambient ι κ) : ℝ := Real.sqrt
  (Complex.normSq a.1 + (∑ i, Complex.normSq (a.2.1 i)) +
    (∑ i, Complex.normSq (a.2.2.1 i)) + (∑ j, Complex.normSq (a.2.2.2.1 j)) +
    Complex.normSq a.2.2.2.2)

theorem ambientLength_continuous : Continuous (ambientLength (ι := ι) (κ := κ)) := by
  have hc := Complex.continuous_normSq
  unfold ambientLength
  fun_prop

theorem ambientLength_smul {r : ℝ} (hr : 0 ≤ r) (a : Ambient ι κ) :
    ambientLength ((r : ℂ) • a) = r * ambientLength a := by
  simp only [ambientLength, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    map_mul, Complex.normSq_ofReal, ← Finset.mul_sum, ← mul_add]
  rw [Real.sqrt_mul (mul_nonneg hr hr), Real.sqrt_mul_self hr]

/-- A uniform test for the differential of Re τ on the complex family.
At each point there is a tangent vector of Euclidean length at most one
on which dτ has the same strictly positive real value. -/
theorem parameter_lower_bound (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ segment L ℓ d, ∃ p : ℂ → Ambient ι κ,
      ContDiff ℂ ∞ p ∧ p a.1 = a ∧ (∀ t, p t ∈ patch L ℓ) ∧
      (fderiv ℂ p a.1 (δ : ℂ)).1 = (δ : ℂ) ∧ ambientLength (fderiv ℂ p a.1 (δ : ℂ)) ≤ 1 := by
  obtain ⟨C, _, hC⟩ := uniform_lift hL h
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Ambient ι κ) C).exists_bound_of_continuousOn
    ambientLength_continuous.continuousOn
  let δ := (max B 1)⁻¹
  have hb : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hd : 0 < δ := inv_pos.mpr hb
  refine ⟨δ, hd, ?_⟩
  intro a ha
  obtain ⟨p, hp, he, hm, _, hu, hn⟩ := hC a ha
  have hv : fderiv ℂ p a.1 (δ : ℂ) = (δ : ℂ) • fderiv ℂ p a.1 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  refine ⟨p, hp, he, hm, ?_, ?_⟩
  · rw [hv, Prod.smul_fst, hu, smul_eq_mul, mul_one]
  · have hle := hB _ (Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hn))
    rw [hv, ambientLength_smul hd.le]
    calc
      _ ≤ δ * max B 1 := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hle.trans (le_max_left _ _))) hd.le
      _ = 1 := inv_mul_cancel₀ hb.ne'

/-- The assertions about a single regular residual value. The complex
chart is open in the family and covers the entire joint level. The
real level has its own submersion charts in the original topology. -/
structure RegularFamily (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (d : ℝ) : Prop where
  neighbourhood : IsOpen (good (κ := κ) ℓ) ∧ joint L ℓ d ⊆ patch L ℓ
  complexFamily : ∃ cs : ChartedSpace (Model ι κ) (patch L ℓ), letI := cs
    IsManifold 𝓘(ℂ, Model ι κ) ∞ (patch L ℓ) ∧
    Manifold.IsSubmersion 𝓘(ℂ, Model ι κ) 𝓘(ℂ, ℂ) ∞ (fun a : patch L ℓ => a.val.1) ∧
    ContMDiff 𝓘(ℂ, Model ι κ) 𝓘(ℂ, Ambient ι κ) ∞ (Subtype.val : patch L ℓ → Ambient ι κ)
  jointLevel : ∃ cs : ChartedSpace (JointModel ι κ) (joint L ℓ d), letI := cs
    IsManifold 𝓘(ℝ, JointModel ι κ) ∞ (joint L ℓ d) ∧
    Manifold.IsSubmersion 𝓘(ℝ, JointModel ι κ) 𝓘(ℝ, ℂ) ∞ (fun a : joint L ℓ d => a.val.1) ∧
    ContMDiff 𝓘(ℝ, JointModel ι κ) 𝓘(ℝ, Ambient ι κ) ∞ (Subtype.val : joint L ℓ d → Ambient ι κ)
  onto : Function.Surjective (fun a : joint L ℓ d => a.val.1)
  sections : ∀ a ∈ joint L ℓ d, ∃ (D : Set ℂ) (σ : ℂ → Ambient ι κ), IsOpen D ∧
    a.1 ∈ D ∧ ContDiffOn ℝ ∞ σ D ∧ σ a.1 = a ∧ Set.MapsTo σ D (joint L ℓ d) ∧
    (∀ t ∈ D, (σ t).1 = t) ∧ ∀ t ∈ D, ∀ u, (fderiv ℝ σ t u).1 = u
  compactSegment : IsCompact (segment L ℓ d)
  uniform : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ segment L ℓ d, ∃ p : ℂ → Ambient ι κ,
    ContDiff ℂ ∞ p ∧ p a.1 = a ∧ (∀ t, p t ∈ patch L ℓ) ∧
    (fderiv ℂ p a.1 (δ : ℂ)).1 = (δ : ℂ) ∧ ambientLength (fderiv ℂ p a.1 (δ : ℂ)) ≤ 1

/-- The regular-family assertion used in Theorem 3.1, including τ = 0. -/
theorem regularFamily (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    RegularFamily L ℓ d where
  neighbourhood := ⟨good_open ℓ, joint_subset_patch h⟩
  complexFamily := by
    obtain ⟨cs, hm, hs, hi, _⟩ := upstairsSubmersion hL ℓ
    exact ⟨cs, hm, hs, hi⟩
  jointLevel := jointSubmersion hL h
  onto := joint_parameter_surjective L h
  sections _ ha := joint_local_section hL h ha
  compactSegment := segment_compact hL ℓ d
  uniform := parameter_lower_bound hL h

end Cutting.Degeneration.Transport

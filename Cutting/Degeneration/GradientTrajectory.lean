module

public import Cutting.Degeneration.FamilyField
public import Cutting.Degeneration.HorizontalCurves
public import Cutting.Degeneration.CompactGradientCurves

/-!
# Trajectories on a fixed regular level

The parameter and the moments can be computed on any interval where
a solution exists. This makes the compact joint level available for
the continuation argument, even when the initial point lies at zero.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {b : Model ι κ}

variable {d : ℝ} {D : Set ℝ} {p : ℝ → Model ι κ}

theorem gradient_curve_parameter (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hs : Convex ℝ D) (hp : Set.MapsTo p D (domain ι κ))
    (hd : ∀ t ∈ D, HasDerivAt p (gradientHamiltonian L ℓ (p t)) t)
    (h₀ : 0 ∈ D) {t : ℝ} (ht : t ∈ D) :
    (p t).1 = (p 0).1 - (t : ℂ) := by
  have he := curve_parameter (p := p) (v := gradientHamiltonian L ℓ ∘ p) hs
    (fun s h => (hd s h).hasDerivWithinAt)
    (fun _ h => gradientHamiltonian_parameter hL ℓ (hp h)) h₀ ht
  rwa [sub_zero] at he

/-- The actual trajectory in the coordinates carrying the flat metric. -/
theorem gradient_curve_deriv (hL : Function.Injective L) (ℓ : ι → ℝ)
    {t : ℝ} (hp : p t ∈ domain ι κ)
    (hd : HasDerivAt p (gradientHamiltonian L ℓ (p t)) t) :
    HasDerivAt (writeChart L ℓ ∘ p) (familyField L (writeChart L ℓ (p t))) t := by
  rw [familyField_chart hL ℓ hp]
  exact (((writeChart_smooth L ℓ hp).restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt t hd

theorem gradient_curve_level (hL : Function.Injective L) (hs : Convex ℝ D)
    (hp : Set.MapsTo p D (domain ι κ))
    (hd : ∀ t ∈ D, HasDerivAt p (gradientHamiltonian L ℓ (p t)) t)
    (h₀ : 0 ∈ D) (ha : writeChart L ℓ (p 0) ∈ joint L ℓ d) {t : ℝ} (ht : t ∈ D) :
    writeChart L ℓ (p t) ∈ joint L ℓ d ∧
    coordMoment (writeChart L ℓ (p t)).2.2.2.2 =
      coordMoment (writeChart L ℓ (p 0)).2.2.2.2 := by
  obtain ⟨hb,hc,hy⟩ := horizontal_curve_moments L ℓ (v := gradientHamiltonian L ℓ ∘ p)
    hs hp (fun s h => (hd s h).hasDerivWithinAt)
    (fun _ h => gradientHamiltonian_horizontal hL ℓ (hp h)) h₀ ht
  exact ⟨⟨(write_maps L ℓ (hp ht)).1, hb.symm.trans ha.2.1, hc.symm.trans ha.2.2⟩, hy.symm⟩

/-- In chart coordinates the whole level over the closed segment is
compact, even though the chart itself has an open domain. -/
def chartSegment (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (d : ℝ) : Set (Model ι κ) :=
  domain ι κ ∩ writeChart L ℓ ⁻¹' segment L ℓ d

theorem chartSegment_compact (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    IsCompact (chartSegment L ℓ d) := by
  obtain ⟨R, hR⟩ := decoder_exists hL
  have he : chartSegment L ℓ d = readChart R ℓ '' segment L ℓ d := by
    ext b
    constructor
    · rintro ⟨hb, ha⟩
      exact ⟨_, ha, read_write hR ℓ hb⟩
    · rintro ⟨a, ha, rfl⟩
      have he := joint_subset_patch h ha.1
      exact ⟨he.2, Set.mem_preimage.mpr ((write_read hR he).symm ▸ ha)⟩
  rw [he]
  exact (segment_compact hL ℓ d).image (readChart_smooth R ℓ).continuous

/-- Starting over s, all times in [s−1,s] have parameter in [0,1]. -/
theorem gradient_curve_stays (hL : Function.Injective L) {s : ℝ}
    (hb : b ∈ chartSegment L ℓ d) (htau : b.1 = (s : ℂ))
    (p : ℝ → Model ι κ) (D : Set ℝ) (hs : Convex ℝ D) (h₀ : 0 ∈ D)
    (he : p 0 = b) (hp : Set.MapsTo p D (domain ι κ))
    (hd : ∀ t ∈ D, HasDerivAt p (gradientHamiltonian L ℓ (p t)) t) :
    ∀ t ∈ D ∩ Set.Icc (s - 1) s, p t ∈ chartSegment L ℓ d := by
  rintro t ⟨ht, ht₁, ht₂⟩
  have ha : writeChart L ℓ (p 0) ∈ joint L ℓ d := he.symm ▸ hb.2.1
  refine ⟨hp ht, (gradient_curve_level hL hs hp hd h₀ ha ht).1,
    s - t, ⟨sub_nonneg.mpr ht₂, sub_le_comm.mp ht₁⟩, ?_⟩
  change ((s - t : ℝ) : ℂ) = (p t).1
  rw [gradient_curve_parameter hL ℓ hs hp hd h₀ ht, he, htau, Complex.ofReal_sub]

end Cutting.Degeneration.Transport

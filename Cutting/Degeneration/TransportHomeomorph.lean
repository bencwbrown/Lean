module

public import Cutting.Degeneration.GradientDependence
public import Cutting.Degeneration.RegularTransport

/-!
# Continuous transport in the original topology

Uniqueness lets us work with independently chosen solution curves.
Continuity at time zero propagates to any common time. The two
endpoints may have different open intervals of existence.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {b : Model ι κ}

variable {d s r t : ℝ}

/-- Continuous dependence for any family of starting points in one
chart. It suffices to have a solution joining each pair of endpoints. -/
theorem continuous_of_fieldTransport {X : Type*} [TopologicalSpace X]
    {u v : X → Ambient ι κ} (hL : Function.Injective L) (hu : Continuous u)
    (hf : ∀ x, FieldTransport L ℓ t (u x) (v x)) : Continuous v := by
  choose D p ho hc hz ht hm hd h₀ h₁ using hf
  obtain ⟨R,hR⟩ := decoder_exists hL
  have he : (fun x => p x 0) = readChart R ℓ ∘ u := by
    funext x
    rw [Function.comp_apply, ← h₀ x, read_write hR ℓ (hm x (hz x))]
  have hp : Continuous (fun x => p x 0) := he.symm ▸ (readChart_smooth R ℓ).continuous.comp hu
  have hw : v = writeChart L ℓ ∘ (fun x => p x t) := funext fun x => (h₁ x).symm
  rw [hw]
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (writeChart_smooth L ℓ (hm x (ht x))).continuousAt.comp (f := fun y => p y t)
    (gradientCurve_continuousAt (x := x) hL ℓ ho hc hm hd hz hp.continuousAt ht)

theorem moveLevel_continuous (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (moveLevel hL h hs hr) :=
  continuous_induced_rng.mpr
    (continuous_of_fieldTransport hL continuous_subtypeVal (moveLevel_spec hL h hs hr))

/-- The full regular joint fibres are homeomorphic by following the
gradient–Hamiltonian field. The inverse follows it for the opposite time. -/
def regularTransportHomeomorph (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    levelAt L ℓ d s ≃ₜ levelAt L ℓ d r where
  toEquiv := regularTransport hL h hs hr
  continuous_toFun := moveLevel_continuous hL h hs hr
  continuous_invFun := moveLevel_continuous hL h hr hs

/-- Restriction to the two fibres in Theorem 3.1. -/
def regularEndpoint (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    levelAt L ℓ d 1 ≃ₜ levelAt L ℓ d 0 :=
  regularTransportHomeomorph hL h ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩

theorem regularEndpoint_spec (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (a : levelAt L ℓ d 1) : FieldTransport L ℓ 1 a.val (regularEndpoint hL h a).val := by
  have he := moveLevel_spec hL h ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ a
  rw [sub_zero] at he
  exact he

theorem regularEndpoint_symm_spec (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (a : levelAt L ℓ d 0) :
    FieldTransport L ℓ (-1) a.val ((regularEndpoint hL h).symm a).val := by
  have he := (regularEndpoint_spec hL h ((regularEndpoint hL h).symm a)).reverse
  rwa [Homeomorph.apply_symm_apply] at he

end Cutting.Degeneration.Transport

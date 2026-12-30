module

public import Cutting.Degeneration.PositiveFlow
public import Cutting.Degeneration.FlatChords
public import Cutting.Degeneration.UniformGradient
public import Cutting.Degeneration.CommonMoments
import Mathlib.Tactic.FieldSimp

/-!
# Theorem 3.1. The continuous extension step

A jointly continuous positive-time solution extends on the same
space of starting points, with no restrictions on residual values.
The bounds include all starting points at once. Existence and
continuity of the input solution for positive times are separate
from taking the limit at zero.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

open Set MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {c : ι → ℂ} {p : Ambient ι κ} {t d : ℝ}
variable {X : Type*} [TopologicalSpace X] {F : ℝ → X → Ambient ι κ}

theorem GradientRate.radius_half {R : GradientRate} (hγ : R.γ = 1/2) (t : ℝ) :
    R.radius t = 2 * Real.sqrt t / R.a := by
  rw [GradientRate.radius, hγ, show (1 : ℝ) - 1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
  have ha := R.ha
  field_simp

/-- The moment map on the source reads the transverse coordinates
at the limit. It makes sense before any torus quotient. -/
def limitMoments (F : ℝ → X → Ambient ι κ) (x : X) :
    (ι → ℝ) × (Option κ → ℝ) :=
  (balance (F 1 x), tailMoment (endpoint F x))

/-- All conclusions concern the specified positive-time solution F.
The parameter t decreases along the elapsed-time field. -/
structure ContinuousExtension (L : Axis κ →L[ℂ] (ι → ℂ)) (d : ℝ)
    (F : ℝ → X → Ambient ι κ) : Prop where
  joint : ContinuousOn (extendFlow F) (Icc 0 1 ×ˢ univ)
  continuous : Continuous (endpoint F)
  uniform : TendstoUniformly F (endpoint F) (𝓝[>] 0)
  length : ∃ a : ℝ, 0 < a ∧ ∀ x : X, ∀ t ∈ Icc (0 : ℝ) (1/2),
    let v := fun u => flatSpeed (deriv (fun s => F s x) u)
    IntervalIntegrable v volume 0 t ∧
      (∫ u in (0 : ℝ)..t, v u) ≤ 2 * Real.sqrt t / a ∧
      flatVariation (fun u => extendFlow F (u,x)) (Icc 0 t) ≤
        ENNReal.ofReal (2 * Real.sqrt t / a)
  central : ∀ x, endpoint F x ∈ levelAt L (balance (F 1 x)) d 0
  auxiliary : ∀ x, coordMoment (endpoint F x).2.2.2.2 = coordMoment (F 1 x).2.2.2.2
  moments : Continuous (limitMoments F)
  regular : ∀ (hL : Function.Injective L) {ℓ : ι → ℝ} (h : RegularLevel ℓ d)
    (x : X) (a : levelAt L ℓ d 1), F 1 x = a.val → endpoint F x = (regularEndpoint hL h a).val

/-- The square-root bound follows from the equations. The flow on the
punctured interval is the only transport input. -/
theorem continuous_extension (hL : Function.Injective L) (haxis : L (1,0) = c)
    (hc : ∀ i, c i ≠ 0) (H : PositiveFlow L d F)
    (hF : ContinuousOn (fun z : ℝ × X => F z.1 z.2) (Ioc 0 1 ×ˢ univ)) :
    ContinuousExtension L d F := by
  obtain ⟨R,hγ,hb⟩ := H.square_root hL haxis hc
  have ht := hb.control
  have he := ht.continuous_endpoint hF
  have h0 := fun x => H.central hL x (ht.tendsto x)
  refine ⟨ht.continuousOn hF, he, ht.uniform, ⟨R.a,R.ha,?_⟩,
    fun x => (h0 x).1, fun x => (h0 x).2, ?_, ?_⟩
  · intro x t h
    obtain ⟨hi,hv⟩ := hb.remaining_length x h.1 h.2
    rw [← GradientRate.radius_half hγ]
    exact ⟨hi,hv,hb.flat_variation x h.2⟩
  · have h1 : Continuous (F 1) := hF.comp_continuous
      (show Continuous (fun x : X => ((1 : ℝ),x)) from continuous_const.prodMk continuous_id)
      (fun _ => ⟨⟨zero_lt_one,le_rfl⟩,mem_univ _⟩)
    exact (balance_continuous.comp h1).prodMk ((tailMoment_smooth ι κ).continuous.comp he)
  · exact fun hL _ h x a ha => H.agrees hL h x a ha

namespace ContinuousExtension

variable (H : ContinuousExtension L d F)
include H

/-- Uniqueness needs only the one-sided limit at each starting point. -/
theorem unique (x : X) {g : ℝ → Ambient ι κ} (hg : ContinuousWithinAt g (Ici 0) 0)
    (he : ∀ t ∈ Ioc (0 : ℝ) 1, F t x = g t) :
    endpoint F x = g 0 := by
  have hlim := hg.mono (Ioi_subset_Ici_self (a := (0 : ℝ)))
  exact tendsto_nhds_unique_of_eventuallyEq (H.uniform.tendsto_at x) hlim
    (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact he t ht)

/-- Equivariance survives the limit for any continuous symmetry,
without assuming a smooth central fibre. -/
theorem equivariant (x y : X) (g : Ambient ι κ → Ambient ι κ) (hg : Continuous g)
    (he : ∀ t ∈ Ioc (0 : ℝ) 1, g (F t x) = F t y) :
    g (endpoint F x) = endpoint F y :=
  tendsto_nhds_unique_of_eventuallyEq
    (hg.continuousAt.tendsto.comp (H.uniform.tendsto_at x)) (H.uniform.tendsto_at y)
    (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact he t ht)

theorem regular_moments (hL : Function.Injective L) {ℓ : ι → ℝ}
    (h : RegularLevel ℓ d) (x : X) (a : levelAt L ℓ d 1) (ha : F 1 x = a.val) :
    limitMoments F x = commonMoments hL d (includeLevel h a) := by
  rw [limitMoments, commonMoments_level, H.regular hL h x a ha, ha, a.property.1.2.1]

end ContinuousExtension

end Cutting.Degeneration.Transport

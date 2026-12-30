module

public import Cutting.Degeneration.ContinuousLimit
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Recovering the central image from positive fibres

A point in a positive fibre can use a different initial condition at
each time. Uniform control of the tail places every limit of such points
in the closure of the endpoint image. For a compact source this image
is closed, so approximating a dense subset of the central fibre suffices.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

variable {X E : Type*} [MetricSpace E]

/-- The point can be approximated at arbitrarily small positive times.
The starting point is free to depend on the tolerance. -/
def Approachable (F : ℝ → X → E) (y : E) : Prop :=
  ∀ ε > 0, ∃ s ∈ Ioc (0 : ℝ) ε, ∃ x, dist y (F s x) < ε

namespace TailControl

variable [Nonempty E] [CompleteSpace E]
variable {F : ℝ → X → E} {R : GradientRate} {δ : ℝ} (h : TailControl F R δ)
include h

theorem mem_closure_range_endpoint_iff {y : E} :
    y ∈ closure (range (endpoint F)) ↔ Approachable F y := by
  rw [Metric.mem_closure_iff]
  have H (ε : ℝ) (hε : 0 < ε) :
      ∃ b > (0 : ℝ), ∀ s ∈ Ioc 0 b, ∀ x, dist (endpoint F x) (F s x) < ε / 2 := by
    have hε' := Metric.tendstoUniformly_iff.mp h.uniform (ε / 2) (half_pos hε)
    exact mem_nhdsGT_iff_exists_Ioc_subset.mp hε'
  constructor
  · intro hy ε hε
    obtain ⟨b,hb,hb'⟩ := H ε hε
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨min b ε, ⟨lt_min hb hε,min_le_right _ _⟩, x, ?_⟩
    have hs := hb' (min b ε) ⟨lt_min hb hε,min_le_left _ _⟩ x
    exact (dist_triangle y (endpoint F x) _).trans_lt
      ((add_lt_add hx hs).trans_eq (add_halves ε))
  · intro hy ε hε
    obtain ⟨b,hb,hb'⟩ := H ε hε
    obtain ⟨s,hs,x,hx⟩ := hy (min b (ε / 2)) (lt_min hb (half_pos hε))
    have h₁ := hx.trans_le (min_le_right _ _)
    have h₂ := hb' s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ x
    rw [dist_comm] at h₂
    exact ⟨endpoint F x, ⟨x,rfl⟩, (dist_triangle y (F s x) _).trans_lt
      ((add_lt_add h₁ h₂).trans_eq (add_halves ε))⟩

variable [TopologicalSpace X] [CompactSpace X]
variable (hc : ContinuousOn (fun z : ℝ × X => F z.1 z.2) (Ioc 0 1 ×ˢ univ))
include hc

theorem mem_range_endpoint_iff {y : E} :
    y ∈ range (endpoint F) ↔ Approachable F y := by
  rw [← h.mem_closure_range_endpoint_iff, (isCompact_range (h.continuous_endpoint hc)).isClosed.closure_eq]

/-- To prove surjectivity it suffices to approximate a dense subset. -/
theorem closure_subset_range_endpoint {S : Set E} (ha : ∀ y ∈ S, Approachable F y) :
    closure S ⊆ range (endpoint F) :=
  closure_minimal (fun y hy => (h.mem_range_endpoint_iff hc).mpr (ha y hy))
    (isCompact_range (h.continuous_endpoint hc)).isClosed

theorem range_endpoint_eq {S T : Set E} (ha : ∀ y ∈ S, Approachable F y)
    (hd : T ⊆ closure S) (ht : ∀ x, endpoint F x ∈ T) : range (endpoint F) = T :=
  Subset.antisymm (range_subset_iff.mpr ht) (hd.trans (h.closure_subset_range_endpoint hc ha))

end TailControl

end Cutting.Degeneration.Transport

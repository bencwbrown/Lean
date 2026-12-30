module

public import Cutting.Degeneration.RemainingLength
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Length bounds including the endpoint

An upper bound for chords by increments of a scalar function
telescopes over every partition. The same estimate controls the
length on the punctured interval and on its continuous extension.
-/

@[expose] public noncomputable section

open Set
namespace Cutting.Degeneration.Transport

variable {s t : ℝ}

section Metric

variable {E : Type*} [PseudoMetricSpace E] {f : ℝ → E} {b : ℝ → ℝ}

/-- A bound independent of the partition controls the supremum defining
the length, whether or not the first point of the interval is included. -/
theorem length_le_of_increments {S : Set ℝ} {lo hi : ℝ}
    (hb : ∀ x ∈ S, lo ≤ b x ∧ b x ≤ hi)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → dist (f x) (f y) ≤ b y - b x) :
    eVariationOn f S ≤ ENNReal.ofReal (hi - lo) := by
  apply iSup_le
  rintro ⟨n,u,hu,huS⟩
  have step (i : ℕ) := h _ (huS i) _ (huS (i+1)) (hu (Nat.le_succ i))
  calc
    ∑ i ∈ Finset.range n, edist (f (u (i+1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (b (u (i+1)) - b (u i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [edist_comm, edist_dist]
        exact ENNReal.ofReal_le_ofReal (step i)
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (b (u (i+1)) - b (u i))) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => dist_nonneg.trans (step i))).symm
    _ = ENNReal.ofReal (b (u n) - b (u 0)) := by
      rw [Finset.sum_range_sub (fun i => b (u i))]
    _ ≤ ENNReal.ofReal (hi - lo) :=
      ENNReal.ofReal_le_ofReal (sub_le_sub (hb _ (huS n)).2 (hb _ (huS 0)).1)

/-- This applies to a curve with its limiting value at zero. No
derivative at the endpoint is needed. -/
theorem length_le_of_dist_le
    (h : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, x ≤ y → dist (f x) (f y) ≤ b y - b x) :
    eVariationOn f (Icc s t) ≤ ENNReal.ofReal (b t - b s) := by
  refine length_le_of_increments ?_ h
  intro x hx
  have hst := hx.1.trans hx.2
  exact ⟨sub_nonneg.mp (dist_nonneg.trans (h s (left_mem_Icc.mpr hst) x hx hx.1)),
    sub_nonneg.mp (dist_nonneg.trans (h x hx t (right_mem_Icc.mpr hst) hx.2))⟩

end Metric

/-- Finite remaining length before adding the endpoint. -/
theorem GradientRate.variation_le (R : GradientRate)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ∀ u ∈ Ioc 0 t, ∃ v, HasDerivAt f v u ∧ ‖v‖ ≤ R.speed u) :
    eVariationOn f (Ioc 0 t) ≤ ENNReal.ofReal (R.radius t) := by
  have h (x) (hx : x ∈ Ioc 0 t) (y) (hy : y ∈ Ioc 0 t) (hxy : x ≤ y) :
      dist (f x) (f y) ≤ R.radius y - R.radius x :=
    R.dist_le hx.1 hxy fun z hz => hf z ⟨hx.1.trans_le hz.1, hz.2.trans hy.2⟩
  rw [← sub_zero (R.radius t)]
  refine length_le_of_increments ?_ h
  intro x hx
  exact ⟨R.radius_nonneg hx.1.le,
    sub_nonneg.mp (dist_nonneg.trans (h x hx t ⟨hx.1.trans_le hx.2,le_rfl⟩ hx.2))⟩

end Cutting.Degeneration.Transport

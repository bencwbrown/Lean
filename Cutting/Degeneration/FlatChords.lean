module

public import Cutting.Degeneration.FlatTravel
public import Cutting.Degeneration.GradientLower
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Chords and total variation for the period-one metric

Project onto the direction of a chord with the flat pairing. The
scalar velocity is bounded by the flat speed. Its increment recovers
the chord length exactly. This gives the same estimate for every
partition, including those with a vertex at remaining time zero.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

variable {ι κ X : Type*} [Fintype ι] [Fintype κ]

private def chordProjection (v : Ambient ι κ) : Ambient ι κ →L[ℝ] ℝ :=
  (flatSpeed v)⁻¹ • flatMetric ι κ v

private theorem chordProjection_self (v : Ambient ι κ) :
    chordProjection v v = flatSpeed v := by
  have he : flatSpeed v ^ 2 = flatMetric ι κ v v := Real.sq_sqrt (flatMetric_nonneg v)
  change (flatSpeed v)⁻¹ * flatMetric ι κ v v = flatSpeed v
  rw [← he, sq, ← mul_assoc]
  by_cases hv : flatSpeed v = 0
  · simp [hv]
  · rw [inv_mul_cancel₀ hv, one_mul]

private theorem chordProjection_bound (v u : Ambient ι κ) :
    ‖chordProjection v u‖ ≤ flatSpeed u := by
  have he : |flatMetric ι κ v u| ≤ flatSpeed v * flatSpeed u := by
    apply abs_le.mpr
    refine ⟨neg_le.mp ?_, flatMetric_le_mul v u⟩
    simpa only [map_neg, flatSpeed_neg] using flatMetric_le_mul v (-u)
  rw [Real.norm_eq_abs]
  change |(flatSpeed v)⁻¹ * flatMetric ι κ v u| ≤ flatSpeed u
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (flatSpeed_nonneg v))]
  rcases (flatSpeed_nonneg v).eq_or_lt with hv | hv
  · rw [← hv, inv_zero, zero_mul]
    exact flatSpeed_nonneg _
  · exact (inv_mul_le_iff₀ hv).mpr he

/-- The supremum of all partition sums, in the metric used for the
gradient and without any comparison factor for the product norm. -/
def flatVariation (f : ℝ → Ambient ι κ) (S : Set ℝ) : ENNReal :=
  ⨆ n : ℕ, ⨆ u : ℕ → ℝ, ⨆ (_ : Monotone u), ⨆ (_ : ∀ i, u i ∈ S),
    ENNReal.ofReal (∑ i ∈ Finset.range n, flatSpeed (f (u (i+1)) - f (u i)))

namespace SpeedBound

variable {F : ℝ → X → Ambient ι κ} {R : GradientRate} {δ s t : ℝ}
variable (h : SpeedBound F R δ)
include h

private theorem projected (v : Ambient ι κ) :
    TailControl (fun u x => chordProjection v (F u x)) R δ := by
  refine ⟨h.1,?_⟩
  intro x a b ha hab hb
  refine R.dist_le (f := fun u => chordProjection v (F u x)) ha hab ?_
  intro u hu
  obtain ⟨w,hw,hle⟩ := h.2 x u ⟨ha.trans_le hu.1,hu.2.trans hb⟩
  exact ⟨chordProjection v w, (chordProjection v).hasFDerivAt.comp_hasDerivAt u hw,
    (chordProjection_bound v w).trans hle⟩

private theorem extend_projected (v : Ambient ι κ) (u : ℝ) (x : X) :
    extendFlow (fun r p => chordProjection v (F r p)) (u,x) =
      chordProjection v (extendFlow F (u,x)) := by
  by_cases hu : u = 0
  · rw [hu, extendFlow_zero, extendFlow_zero]
    exact tendsto_nhds_unique ((h.projected v).tendsto x)
      ((chordProjection v).continuous.continuousAt.tendsto.comp (h.control.tendsto x))
  · simp [extendFlow,hu]

theorem flat_chord (x : X) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ δ) :
    flatSpeed (extendFlow F (s,x) - extendFlow F (t,x)) ≤ R.radius t - R.radius s := by
  let v := extendFlow F (s,x) - extendFlow F (t,x)
  have he := (h.projected v).dist_extendFlow x hs hst ht
  rw [h.extend_projected, h.extend_projected, Real.dist_eq, ← map_sub,
    chordProjection_self, abs_of_nonneg (flatSpeed_nonneg _)] at he
  exact he

theorem flat_partition (x : X) (ht : t ≤ δ) (n : ℕ) (u : ℕ → ℝ)
    (hu : Monotone u) (huS : ∀ i, u i ∈ Icc 0 t) :
    (∑ i ∈ Finset.range n,
      flatSpeed (extendFlow F (u (i+1),x) - extendFlow F (u i,x))) ≤ R.radius t := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, (R.radius (u (i+1)) - R.radius (u i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← flatSpeed_neg, neg_sub]
      exact h.flat_chord x (huS i).1 (hu (Nat.le_succ i)) ((huS (i+1)).2.trans ht)
    _ = R.radius (u n) - R.radius (u 0) := Finset.sum_range_sub (fun i => R.radius (u i)) n
    _ ≤ R.radius (u n) := sub_le_self _ (R.radius_nonneg (huS 0).1)
    _ ≤ R.radius t := sub_nonneg.mp ((flatSpeed_nonneg _).trans
      (h.flat_chord x (huS n).1 (huS n).2 ht))

theorem flat_variation (x : X) (ht : t ≤ δ) :
    flatVariation (fun u => extendFlow F (u,x)) (Icc 0 t) ≤ ENNReal.ofReal (R.radius t) := by
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => iSup_le fun huS => ?_
  exact ENNReal.ofReal_le_ofReal (h.flat_partition x ht n u hu huS)

end SpeedBound

end Cutting.Degeneration.Transport

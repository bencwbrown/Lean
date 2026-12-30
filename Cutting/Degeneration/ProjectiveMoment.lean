module

public import Cutting.Degeneration.ToricCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The projective moment simplex

The ratio of squared moduli is independent of a homogeneous representative.
On the sphere at level r it gives the period-one coordinate moments.
Taking the nonnegative real square roots of twice the barycentric
coordinates produces a representative over every point of the closed
simplex, including each face.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff
open Filter Topology Projectivization
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

theorem toricMoment_mk (r : ℝ) (z : V κ) (hz : z ≠ 0) (j : κ) :
    toricMoment r (mk ℂ z hz) j = weight r j z := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ z hz
  have hn := (Complex.normSq_pos.mpr a.ne_zero).ne'
  unfold toricMoment weight
  rw [← ha, Units.smul_def, sq_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    map_mul, mul_left_comm, mul_div_mul_left _ _ hn]

theorem toricMoment_level (r : ℝ) (z : V κ) (hz : z ≠ 0) (hs : sq z = 2 * r) (j : κ) :
    toricMoment r (mk ℂ z hz) j = coordMoment (z.2 j) := by
  have hr : r ≠ 0 := fun e => (sq_pos hz).ne' (by rw [hs, e, mul_zero])
  rw [toricMoment_mk, weight, hs, coordMoment]
  field_simp

theorem toricMoment_chart (r : ℝ) (i : Option κ) :
    ContDiff ℝ ∞ (toricMoment r ∘ chartPoint i) := by
  have he : toricMoment r ∘ chartPoint i =
      fun w j => weight r j (chartLift i w) :=
    funext fun w => funext fun j => toricMoment_mk r _ (chartLift_ne_zero i w) j
  rw [he]
  refine contDiff_pi.mpr fun j => ?_
  have h : ContDiff ℝ ∞ (fun w => (chartLift i w).2 j) :=
    contDiff_pi.mp (chartLift_contDiff i).snd j
  exact (contDiff_const.mul (normSq_contDiff.comp h)).div
    (sq_contDiff.comp (chartLift_contDiff i)) fun w => (sq_pos (chartLift_ne_zero i w)).ne'

/-- The moment map is smooth on all of projective space. -/
theorem toricMoment_smooth (κ : Type*) [Fintype κ] (r : ℝ) :
    ContMDiff 𝓘(ℝ,κ → ℂ) 𝓘(ℝ,κ → ℝ) ∞ (toricMoment (κ := κ) r) := by
  intro p
  obtain ⟨i,hi⟩ := exists_swapCoord_fst p.rep_ne_zero
  have hp : p ∈ chartDomain i := hi
  have hc := (chartCoord_contMDiffOn i).contMDiffAt ((isOpen_chartDomain i).mem_nhds hp)
  have hw := contMDiffAt_iff_contDiffAt.mpr
    ((toricMoment_chart r i).contDiffAt (x := chartCoord i p))
  refine (hw.comp p hc).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_chartDomain i).eventually_mem hp] with q hq
  exact congrArg (toricMoment r) ((affineChart i).left_inv hq).symm

theorem toricMoment_mem {r : ℝ} (hr : 0 < r) (p : Projectivization ℂ (V κ)) :
    toricMoment r p ∈ momentSimplex κ r := by
  have hp := sq_pos p.rep_ne_zero
  refine ⟨fun j => div_nonneg (mul_nonneg hr.le (Complex.normSq_nonneg _)) hp.le, ?_⟩
  simp only [toricMoment, weight, ← Finset.sum_div, ← Finset.mul_sum]
  rw [div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Complex.normSq_nonneg _)) hr.le

/-- Every tuple in the simplex occurs, even if the distinguished
coordinate or any collection of other coordinates vanishes. -/
theorem toricMoment_range (κ : Type*) [Fintype κ] {r : ℝ} (hr : 0 < r) :
    Set.range (toricMoment (κ := κ) r) = momentSimplex κ r := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (toricMoment_mem hr)) ?_
  intro m hm
  let z : V κ := (Real.sqrt (2 * (r - ∑ j, m j)), fun j => Real.sqrt (2 * m j))
  have hq : Complex.normSq z.1 = 2 * (r - ∑ j, m j) := by
    exact (Complex.normSq_ofReal _).trans
      (Real.mul_self_sqrt (mul_nonneg zero_le_two (sub_nonneg.mpr hm.2)))
  have hu (j : κ) : Complex.normSq (z.2 j) = 2 * m j := by
    exact (Complex.normSq_ofReal _).trans
      (Real.mul_self_sqrt (mul_nonneg zero_le_two (hm.1 j)))
  have hs : sq z = 2 * r := by
    simp only [sq, hq, hu, ← Finset.mul_sum]
    ring
  have hz : z ≠ 0 := by
    intro he
    exact (mul_pos zero_lt_two hr).ne (by rw [← hs, he, sq_zero])
  refine ⟨mk ℂ z hz, funext fun j => ?_⟩
  rw [toricMoment_level r z hz hs, coordMoment, hu, mul_div_cancel_left₀ _ two_ne_zero]

end Cutting.Degeneration.Hopf

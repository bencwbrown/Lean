module

public import Cutting.Degeneration.FubiniStudy
public import Cutting.Degeneration.HopfAtlas

/-!
# The symplectic form on the projective atlas

Dehomogenising any nonzero vector changes it by a scalar depending on
that vector. The derivative of the scalar disappears by horizontality.
Consequently the affine forms agree on overlaps and evaluate correctly
on arbitrary lifts, including lifts with a nonzero phase velocity.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

open Filter Topology

theorem chart_horizontal_ne_zero (i : Option κ) (w : κ → ℂ) {u : κ → ℂ} (hu : u ≠ 0) :
    horizontal (chartLift i w) (swapCoord i (0, u)) ≠ 0 := by
  let a := -(herm (chartLift i w) (swapCoord i (0, u)) / (sq (chartLift i w) : ℂ))
  intro he
  change swapCoord i (0, u) + a • chartLift i w = 0 at he
  have h := congrArg (swapCoord i) he
  rw [map_add, map_smul, swapCoord_swapCoord, swapCoord_chartLift, map_zero] at h
  have ha : a = 0 := by simpa using congrArg Prod.fst h
  rw [ha, zero_smul, add_zero] at h
  exact hu (congrArg Prod.snd h)

theorem fsChart_positive (i : Option κ) (w : κ → ℂ) {u : κ → ℂ} (hu : u ≠ 0) :
    0 < fsChart i w ![u, Complex.I • u] := by
  have he : (0, Complex.I • u) = Complex.I • ((0, u) : V κ) :=
    Prod.ext (smul_zero _).symm rfl
  rw [fsChart_apply, chartLift_fderiv, chartLift_fderiv, he, map_smul]
  exact fs_positive (chartLift_ne_zero i w) (chart_horizontal_ne_zero i w hu)

theorem fsChart_nondegenerate (i : Option κ) (w u : κ → ℂ)
    (hu : ∀ v, fsChart i w ![u, v] = 0) : u = 0 := by
  by_contra h
  exact (fsChart_positive i w h).ne' (hu _)

/-- The chart formula holds for all tangent lifts to the punctured
vector space, without imposing a choice of local section. -/
theorem fs_dehom (i : Option κ) {z : V κ} (hi : (swapCoord i z).1 ≠ 0)
    (u v : V κ) :
    fsChart i (dehom i z) ![fderiv ℝ (dehom i) z u, fderiv ℝ (dehom i) z v] =
      fs z u v := by
  let a : V κ → ℂ := fun p => (swapCoord i p).1⁻¹
  have hz : z ≠ 0 := by
    rintro rfl
    simp at hi
  have hs : ContDiff ℝ ∞ (swapCoord i) := ((swapCoord i).restrictScalars ℝ).contDiff
  have ha : DifferentiableAt ℝ a z := (hs.fst.contDiffAt.inv hi).differentiableAt (by simp)
  have he : chartLift i ∘ dehom i =ᶠ[𝓝 z] a • (id : V κ → V κ) := by
    filter_upwards [hs.fst.continuous.continuousAt.eventually_ne hi] with p hp
    exact chartLift_dehom i p hp
  have hc := fderiv_comp z ((chartLift_contDiff i).differentiable (by simp) (dehom i z))
    ((dehom_contDiffAt i hi).differentiableAt (by simp))
  rw [fsChart_apply]
  change fs ((chartLift i ∘ dehom i) z)
    (((fderiv ℝ (chartLift i) (dehom i z)).comp (fderiv ℝ (dehom i) z)) u)
    (((fderiv ℝ (chartLift i) (dehom i z)).comp (fderiv ℝ (dehom i) z)) v) = _
  rw [← hc, he.eq_of_nhds, he.fderiv_eq]
  simpa only [fderiv_id, ContinuousLinearMap.id_apply, id_eq] using
    fs_rescale (differentiableAt_id (𝕜 := ℝ) (x := z)) ha hz (inv_ne_zero hi) u v

/-- The pullback identity on every pairwise overlap. -/
theorem fsChart_overlap (i j : Option κ) {w : κ → ℂ}
    (h : (swapCoord j (chartLift i w)).1 ≠ 0) (u v : κ → ℂ) :
    fsChart j (chartTransition i j w)
      ![fderiv ℝ (chartTransition i j) w u, fderiv ℝ (chartTransition i j) w v] =
      fsChart i w ![u, v] := by
  have hc := fderiv_comp w ((dehom_contDiffAt j h).differentiableAt (by simp))
    ((chartLift_contDiff i).differentiable (by simp) w)
  rw [fsChart_apply i]
  change fsChart j (dehom j (chartLift i w))
    ![fderiv ℝ (dehom j ∘ chartLift i) w u, fderiv ℝ (dehom j ∘ chartLift i) w v] = _
  rw [hc]
  exact fs_dehom j h _ _

end Cutting.Degeneration.Hopf

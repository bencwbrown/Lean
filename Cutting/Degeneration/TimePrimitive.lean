module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Integration in the space of continuous paths

A path on the compact time interval extends constantly past its ends.
Integration from zero then gives a bounded linear operator on the same
space of paths. Inside the interval the derivative recovers the original
path, which will convert the implicit integral equation into an ODE.
-/

@[expose] public noncomputable section

open Set Filter Topology
namespace Cutting.Degeneration.Transport

abbrev Time (ε : ℝ) := Set.Icc (-ε) ε

variable {ε : ℝ} [Fact (0 < ε)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def timeProj (ε : ℝ) [Fact (0 < ε)] : ℝ → Time ε :=
  Set.projIcc (-ε) ε (neg_le_self (Fact.out : 0 < ε).le)

theorem timeProj_continuous (ε : ℝ) [Fact (0 < ε)] : Continuous (timeProj ε) :=
  continuous_projIcc

theorem timeProj_of_mem {t : ℝ} (ht : t ∈ Time ε) :
    timeProj ε t = ⟨t, ht⟩ :=
  Set.projIcc_of_mem _ ht

@[simp] theorem timeProj_val (t : Time ε) : timeProj ε t = t :=
  Set.projIcc_val _ t

/-- The continuous path of partial integrals. -/
def timeIntegral (p : C(Time ε, E)) : C(Time ε, E) where
  toFun t := ∫ u in (0 : ℝ)..(t : ℝ), p (timeProj ε u)
  continuous_toFun := by
    have hc : Continuous (fun u => p (timeProj ε u)) :=
      p.continuous.comp (timeProj_continuous ε)
    have hd : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, p (timeProj ε u)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
    exact hd.comp continuous_subtypeVal

/-- Integration is linear before considering its sup-norm estimate. -/
def primitiveLinear (ε : ℝ) [Fact (0 < ε)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    C(Time ε, E) →ₗ[ℝ] C(Time ε, E) where
  toFun := timeIntegral
  map_add' p q := by
    ext t
    exact intervalIntegral.integral_add
      ((p.continuous.comp (timeProj_continuous ε)).intervalIntegrable _ _)
      ((q.continuous.comp (timeProj_continuous ε)).intervalIntegrable _ _)
  map_smul' a p := by
    ext t
    exact intervalIntegral.integral_smul a (fun u => p (timeProj ε u))

theorem primitive_bound (p : C(Time ε, E)) :
    ‖primitiveLinear ε E p‖ ≤ ε * ‖p‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (Fact.out : 0 < ε).le (norm_nonneg p))).mpr ?_
  intro t
  change ‖∫ u in (0 : ℝ)..(t : ℝ), p (timeProj ε u)‖ ≤ ε * ‖p‖
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun u _ => p.norm_coe_le_norm (timeProj ε u))).trans
  rw [sub_zero, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr t.property) (norm_nonneg _)

/-- Integrate a continuous path starting at time zero. -/
def primitive (ε : ℝ) [Fact (0 < ε)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    C(Time ε, E) →L[ℝ] C(Time ε, E) :=
  (primitiveLinear ε E).mkContinuous ε primitive_bound

theorem primitive_norm_le (ε : ℝ) [Fact (0 < ε)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ‖primitive ε E‖ ≤ ε :=
  LinearMap.mkContinuous_norm_le (primitiveLinear ε E) (Fact.out : 0 < ε).le primitive_bound

theorem primitive_apply (p : C(Time ε, E)) (t : Time ε) :
    primitive ε E p t = ∫ u in (0 : ℝ)..(t : ℝ), p (timeProj ε u) := rfl

@[simp] theorem primitive_zero (p : C(Time ε, E)) :
    primitive ε E p (timeProj ε 0) = 0 := by
  have h : 0 ∈ Time ε := ⟨neg_nonpos.mpr (Fact.out : 0 < ε).le, (Fact.out : 0 < ε).le⟩
  rw [timeProj_of_mem h, primitive_apply]
  exact intervalIntegral.integral_same

theorem primitive_hasDerivAt (p : C(Time ε, E)) {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) :
    HasDerivAt (fun u => primitive ε E p (timeProj ε u)) (p (timeProj ε t)) t := by
  have hc : Continuous (fun u => p (timeProj ε u)) :=
    p.continuous.comp (timeProj_continuous ε)
  refine (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  rw [timeProj_of_mem hu]
  rfl

end Cutting.Degeneration.Transport

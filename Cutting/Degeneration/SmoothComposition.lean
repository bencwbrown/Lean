module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth composition on continuous paths

For a smooth vector field on an open domain, composition acts smoothly
on the open set of continuous paths with image in the domain. Its
derivative acts pointwise, with the error estimate uniform on the
compact parameter space.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology Metric
namespace Cutting.Degeneration.Transport

universe w
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable {E F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {u : C(K,E)} {f : E → F}


/-- Postcomposition on paths, extended by zero if the composite fails to be continuous. -/
def superpose (f : E → F) (u : C(K,E)) : C(K,F) := by
  classical
  exact if h : Continuous (f ∘ u) then ⟨_, h⟩ else 0

omit [CompactSpace K] in
theorem superpose_apply (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hu : ∀ t, u t ∈ S) (t : K) : superpose f u t = f (u t) := by
  have hc : Continuous (f ∘ u) := continuous_iff_continuousAt.mpr fun x =>
    (hf.continuousOn.continuousAt (ho.mem_nhds (hu x))).comp u.continuous.continuousAt
  rw [superpose, dite_eq_left hc]
  rfl

omit [NormedSpace ℝ E] in
theorem superpose_eventually (ho : IsOpen S) (hu : ∀ t, u t ∈ S) :
    ∀ᶠ v in 𝓝 u, ∀ t, v t ∈ S :=
  (ContinuousMap.eventually_mapsTo isCompact_univ ho (fun x _ => hu x)).mono
    fun _ hv t => hv (Set.mem_univ t)

/-- A continuous family of operators acts by pointwise evaluation on paths. -/
def pointwise : C(K, E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F) := by
  let B : C(K,E →L[ℝ] F) →ₗ[ℝ] C(K,E) →ₗ[ℝ] C(K,F) :=
    LinearMap.mk₂ ℝ (fun P v => (⟨fun t => P t (v t), P.continuous.clm_apply v.continuous⟩ : C(K,F)))
      (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp)
  refine LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K,E →L[ℝ] F)) (F := C(K,E)) (G := C(K,F)) B 1 ?_
  intro P v
  rw [one_mul]
  refine (ContinuousMap.norm_le (B P v) (mul_nonneg (norm_nonneg P) (norm_nonneg v))).mpr fun t => ?_
  exact ((P t).le_opNorm (v t)).trans (mul_le_mul (P.norm_coe_le_norm t)
    (v.norm_coe_le_norm t) (norm_nonneg (v t)) (norm_nonneg P))

@[simp] theorem pointwise_apply (P : C(K,E →L[ℝ] F)) (v : C(K,E)) (t : K) :
    pointwise P v t = P t (v t) := rfl

/-- A single neighbourhood of the path suffices for the linearisation error
at every parameter. We first control both endpoints on the same convex
ball, then use compactness to make the estimates simultaneous. -/
private theorem superpose_remainder (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hu : ∀ t, u t ∈ S) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ v in 𝓝 u, ∀ t ∈ (Set.univ : Set K),
      ‖f (v t) - f (u t) - fderiv ℝ f (u t) (v t - u t)‖ ≤ c * ‖v t - u t‖ := by
  refine isCompact_univ.eventually_forall_of_forall_eventually ?_
  intro t _
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) S := hf.fderiv_of_isOpen ho (by simp)
  have hc' := hfd.continuousOn.continuousAt (ho.mem_nhds (hu t))
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds (hu t))
    (hc'.preimage_mem_nhds (ball_mem_nhds _ (half_pos hc))))
  have hv : Continuous (fun p : C(K,E) × K => p.1 p.2) := continuous_eval
  have hu' : Continuous (fun p : C(K,E) × K => u p.2) := u.continuous.comp continuous_snd
  filter_upwards [hv.continuousAt.preimage_mem_nhds (x := (u,t)) (ball_mem_nhds _ hr),
    hu'.continuousAt.preimage_mem_nhds (x := (u,t)) (ball_mem_nhds _ hr)] with p h₁ h₂
  refine (convex_ball (u t) r).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun z hz => (hf.contDiffAt (ho.mem_nhds (hR hz).1)).differentiableAt (by simp)) ?_ h₂ h₁
  intro z hz
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ (fderiv ℝ f (u t))).trans
    ((add_le_add (Metric.mem_ball.mp (hR hz).2).le (Metric.mem_ball.mp (hR h₂).2).le).trans_eq
      (add_halves c))

theorem superpose_hasFDerivAt (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (hu : ∀ t, u t ∈ S) :
    HasFDerivAt (superpose f) (pointwise (superpose (fderiv ℝ f) u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [superpose_eventually ho hu, superpose_remainder ho hf hu hc] with v hv h
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).mpr fun t => ?_
  simp only [sub_apply, pointwise_apply]
  rw [superpose_apply ho hf hv, superpose_apply ho hf hu,
    superpose_apply ho (hf.fderiv_of_isOpen ho (by simp)) hu]
  exact (h t (Set.mem_univ _)).trans (mul_le_mul_of_nonneg_left ((v-u).norm_coe_le_norm t) hc.le)

theorem superpose_fderiv_apply (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hu : ∀ t, u t ∈ S) (v : C(K,E)) (t : K) :
    fderiv ℝ (superpose f) u v t = fderiv ℝ f (u t) (v t) := by
  rw [(superpose_hasFDerivAt ho hf hu).fderiv, pointwise_apply,
    superpose_apply ho (hf.fderiv_of_isOpen ho (by simp)) hu]

/-- Smooth dependence of the pointwise composite on a whole path in the sup norm. -/
theorem superpose_smooth (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (hu : ∀ t, u t ∈ S) :
    ContDiffAt ℝ ∞ (superpose f) u := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨{v : C(K,E) | ∀ t, v t ∈ S}, superpose_eventually ho hu,
      fun v hv => (superpose_hasFDerivAt ho hf hv).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun v => pointwise (superpose (fderiv ℝ f) v),
      ⟨{v : C(K,E) | ∀ t, v t ∈ S}, superpose_eventually ho hu,
        fun v hv => superpose_hasFDerivAt ho hf hv⟩, ?_⟩
    exact (pointwise (K:=K) (E:=E) (F:=F)).contDiff.contDiffAt.comp u
      (ih (hf.fderiv_of_isOpen ho (by simp)))

end Cutting.Degeneration.Transport

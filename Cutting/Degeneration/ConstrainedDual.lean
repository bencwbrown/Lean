module

public import Cutting.Degeneration.MetricDual
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# A metric dual under varying linear constraints

The gradient must lie in the kernel of the constraint derivative D.
The kernel changes from point to point. A multiplier keeps the system
on a fixed vector space, so ordinary smooth inversion suffices. The
ambient form G only needs to be positive on the kernel itself.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology
namespace Cutting.Degeneration.Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open ContinuousLinearMap in
/-- The block operator sending (u, ℓ) to (G u + ℓ ∘ D, D u). -/
def multiplierMap (G : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] F) :
    (E × (F →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] ℝ) × F :=
  (inl ℝ _ _).comp (G.comp (fst ℝ _ _) + ((compL ℝ E F ℝ).flip D).comp (snd ℝ _ _)) +
    (inr ℝ _ _).comp (D.comp (fst ℝ _ _))

private theorem multiplierMap_apply (G : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] F)
    (p : E × (F →L[ℝ] ℝ)) :
    multiplierMap G D p = (G p.1 + p.2.comp D, D p.1) := by
  change (G p.1 + p.2.comp D, (0 : F)) + ((0 : E →L[ℝ] ℝ), D p.1) = _
  exact Prod.ext (add_zero _) (zero_add _)

private theorem multiplierMap_smooth (G : E →L[ℝ] E →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (multiplierMap G (F := F)) := by
  unfold multiplierMap
  apply ContDiff.add
  · apply ContDiff.clm_comp contDiff_const
    apply ContDiff.add contDiff_const
    apply ContDiff.clm_comp
    · exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F)
        (F := (F →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) (ContinuousLinearMap.compL ℝ E F ℝ).flip
    · exact contDiff_const
  · apply ContDiff.clm_comp contDiff_const
    exact contDiff_id.clm_comp contDiff_const

/-- The metric dual of η restricted to the kernel of D. -/
def constrainedDual (G : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] F) (η : E →L[ℝ] ℝ) : E :=
  ((multiplierMap G D).inverse (η,0)).1

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {G : E →L[ℝ] E →L[ℝ] ℝ} {D : E →L[ℝ] F}

private theorem finrank_covector (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    Module.finrank ℝ (V →L[ℝ] ℝ) = Module.finrank ℝ V := by
  rw [← (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] V →L[ℝ] ℝ).finrank_eq,
    Module.finrank_linearMap_self]

private theorem multiplier_invertible (hD : Function.Surjective D)
    (hG : ∀ u, D u = 0 → u ≠ 0 → 0 < G u u) : (multiplierMap G D).IsInvertible := by
  have hi : Function.Injective (multiplierMap G D).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨v,l⟩ he
    change multiplierMap G D (v,l) = 0 at he
    rw [multiplierMap_apply] at he
    have hv : D v = 0 := congrArg Prod.snd he
    have hl : ∀ w, G v w + l (D w) = 0 := fun w =>
      DFunLike.congr_fun (congrArg Prod.fst he) w
    have hz : v = 0 := by
      by_contra hn
      exact (hG v hv hn).ne' (by simpa only [hv, map_zero, add_zero] using hl v)
    refine Prod.ext hz (ContinuousLinearMap.ext fun y => ?_)
    obtain ⟨w,rfl⟩ := hD y
    have hg : G v w = 0 := by rw [hz, map_zero]; rfl
    change l (D w) = 0
    simpa only [hg, zero_add] using hl w
  have hd : Module.finrank ℝ (E × (F →L[ℝ] ℝ)) =
      Module.finrank ℝ ((E →L[ℝ] ℝ) × F) := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_covector, finrank_covector]
  exact ⟨((multiplierMap G D).toLinearMap.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem constrainedDual_spec (hD : Function.Surjective D)
    (hG : ∀ u, D u = 0 → u ≠ 0 → 0 < G u u) (η : E →L[ℝ] ℝ) :
    D (constrainedDual G D η) = 0 ∧ ∀ v, D v = 0 → G (constrainedDual G D η) v = η v := by
  let p := (multiplierMap G D).inverse (η,0)
  have he : multiplierMap G D p = (η,0) := (multiplier_invertible hD hG).self_apply_inverse _
  rw [multiplierMap_apply] at he
  refine ⟨congrArg Prod.snd he, fun v hv => ?_⟩
  have hl : G p.1 v + p.2 (D v) = η v := DFunLike.congr_fun (congrArg Prod.fst he) v
  rw [hv, map_zero, add_zero] at hl
  exact hl

theorem constrainedDual_smooth (hD : Function.Surjective D)
    (hG : ∀ u, D u = 0 → u ≠ 0 → 0 < G u u) (η : E →L[ℝ] ℝ) :
    ContDiffAt ℝ ∞ (fun A => constrainedDual G A η) D := by
  have := FiniteDimensional.completeSpace ℝ (E × (F →L[ℝ] ℝ))
  exact ((((multiplier_invertible hD hG).contDiffAt_map_inverse).comp D
    (multiplierMap_smooth G).contDiffAt).clm_apply contDiffAt_const).fst

omit [FiniteDimensional ℝ E] in
/-- A fixed right inverse at D gives a right inverse after a small perturbation. -/
theorem surjective_nhds (hD : Function.Surjective D) :
    ∀ᶠ A : E →L[ℝ] F in 𝓝 D, Function.Surjective A := by
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨B,hB⟩ := D.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hD)
  let R := B.toContinuousLinearMap
  have hI : (D.comp R).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ F, ?_⟩
    exact ContinuousLinearMap.ext fun v => (DFunLike.congr_fun hB v).symm
  have hc : Continuous (fun A : E →L[ℝ] F => A.comp R) :=
    continuous_id.clm_comp continuous_const
  filter_upwards [hc.continuousAt.eventually hI.eventually_nhds] with A hA
  intro v
  obtain ⟨u,hu⟩ := hA.surjective v
  exact ⟨R u,hu⟩

end Cutting.Degeneration.Transport

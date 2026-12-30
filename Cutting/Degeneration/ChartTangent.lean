module

public import Cutting.Degeneration.RegularFamily
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Tactic.FinCases

/-!
# Tangent vectors in the coordinates of the family

Differentiate the inverse chart. This lets us measure velocities in
the metric coordinates, with no length assigned to the redundant
graph entries. The differential is injective because the chart has
a smooth left inverse on its open domain.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {b : Model ι κ}

open Filter Topology

abbrev chartTangent (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) :=
  fderiv ℝ (writeChart L ℓ)

theorem chartTangent_smooth (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : ContDiffAt ℝ ∞ (chartTangent L ℓ) b :=
  ((writeChart_smooth L ℓ hb).restrict_scalars ℝ).fderiv_right (by simp)

theorem chartTangent_complex (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (c : ℂ) (u : Model ι κ) :
    chartTangent L ℓ b (c • u) = c • chartTangent L ℓ b u := by
  have h := (writeChart_smooth L ℓ hb).differentiableAt (by simp)
  rw [chartTangent, (h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (writeChart L ℓ) b) c u

theorem chartTangent_parameter (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (u : Model ι κ) : (chartTangent L ℓ b u).1 = u.1 := by
  have h := ((writeChart_smooth L ℓ hb).restrict_scalars ℝ).differentiableAt (by simp)
  exact DFunLike.congr_fun (h.hasFDerivAt.fst.unique (hasFDerivAt_id (𝕜 := ℝ) b).fst) u

theorem chartTangent_injective (hL : Function.Injective L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) : Function.Injective (chartTangent L ℓ b) := by
  obtain ⟨R, hR⟩ := decoder_exists hL
  have hr := ((readChart_smooth R ℓ).restrict_scalars ℝ).differentiable (by simp)
  have hw := ((writeChart_smooth L ℓ hb).restrict_scalars ℝ).differentiableAt (by simp)
  have he : readChart R ℓ ∘ writeChart L ℓ =ᶠ[𝓝 b] id :=
    eventually_of_mem ((domain_open ι κ).mem_nhds hb) (fun _ h => read_write hR ℓ h)
  have hc := (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp b (hr _) hw, fderiv_id] at hc
  refine Function.LeftInverse.injective (g := fderiv ℝ (readChart R ℓ) (writeChart L ℓ b)) ?_
  exact fun u => DFunLike.congr_fun hc u

section Pullback

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

/-- Smoothness of the pullback of a constant real bilinear form as a
map into the space of bilinear forms. -/
theorem smooth_metric_pullback (B : F →L[ℝ] F →L[ℝ] ℝ) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => B.bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  let F₁ : (E →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E F ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let F₂ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hf₁ : ContDiff ℝ ∞ F₁ :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := E →L[ℝ] F →L[ℝ] ℝ)
      (F := F →L[ℝ] E →L[ℝ] ℝ) F₁
  have hf₂ : ContDiff ℝ ∞ F₂ :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := E →L[ℝ] E →L[ℝ] ℝ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) F₂
  exact hf₂.contDiffAt.comp x
    ((hf₁.contDiffAt.comp x ((contDiffAt_const (c := B)).clm_comp hd)).clm_comp hd)

theorem smooth_form_pullback (Ω : F [⋀^Fin 2]→L[ℝ] ℝ) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => Ω.compContinuousLinearMap (fderiv ℝ f y)) x := by
  have he : ContDiff ℝ ∞ (ContinuousAlternatingMap.compContinuousLinearMapCLM :
      (E →L[ℝ] F) → (F [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)) := by
    rw [← contDiffOn_univ]
    exact (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  exact (he.contDiffAt.comp x (hf.fderiv_right (by simp))).clm_apply (contDiffAt_const (c := Ω))

theorem closed_form_pullback (Ω : F [⋀^Fin 2]→L[ℝ] ℝ) (hf : ContDiffAt ℝ ∞ f x) :
    extDeriv (fun y => Ω.compContinuousLinearMap (fderiv ℝ f y)) x = 0 := by
  have hd : extDeriv (fun _ : F => Ω) (f x) = 0 := by
    apply ContinuousAlternatingMap.ext
    intro u
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  exact (extDeriv_pullback («ω» := fun _ : F => Ω) (f := f) (x := x)
    (differentiableAt_const _) hf (by simp)).trans (by rw [hd]; exact ContinuousAlternatingMap.ext fun _ => rfl)

theorem form_skew (Ω : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : Ω ![u,v] = -Ω ![v,u] := by
  have he : ![v,u] ∘ Equiv.swap (0 : Fin 2) 1 = ![u,v] := by
    funext i
    fin_cases i <;> simp
  rw [← he]
  exact Ω.toAlternatingMap.map_swap ![v,u] (by decide : (0 : Fin 2) ≠ 1)

end Pullback

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.VariationPairing
public import Cutting.Degeneration.FamilyVelocity

/-!
# Symplectic transport in ambient coordinates

A smooth map of chart coordinates extends to the ambient space by
reading the coordinates before applying the map. On family velocities
its derivative is determined by the chain rule on the chart. This
transfers the vertical pairing identity to the ambient two-form.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {R : (ι → ℂ) →L[ℂ] Axis κ}
  {b : Model ι κ} {P : Model ι κ → Model ι κ}

/-- The ambient extension is smooth at the given family point. Its
derivative sends vertical family velocities to vertical family velocities
and preserves their symplectic pairing. -/
theorem chart_symplectic_extension (hL : Function.Injective L)
    (hR : Function.LeftInverse R L) (ℓ : ι → ℝ)
    (hb : b ∈ domain ι κ) (hb' : P b ∈ domain ι κ) (hp : ContDiffAt ℝ ∞ P b)
    (hform : ∀ u v : Model ι κ, u.1 = 0 → v.1 = 0 →
      (fderiv ℝ P b u).1 = 0 ∧ (fderiv ℝ P b v).1 = 0 ∧
      inducedForm L ℓ (P b) ![fderiv ℝ P b u, fderiv ℝ P b v] = inducedForm L ℓ b ![u,v]) :
    let a := writeChart L ℓ b
    let F := writeChart L ℓ ∘ P ∘ readChart R ℓ
    ContDiffAt ℝ ∞ F a ∧ ∀ X Y : Ambient ι κ,
      FamilyVelocity L a X → FamilyVelocity L a Y → X.1 = 0 → Y.1 = 0 →
      FamilyVelocity L (F a) (fderiv ℝ F a X) ∧ (fderiv ℝ F a X).1 = 0 ∧
      flatForm ι κ ![fderiv ℝ F a X, fderiv ℝ F a Y] = flatForm ι κ ![X,Y] := by
  intro a F
  have hw := (writeChart_smooth L ℓ hb).restrict_scalars ℝ
  have hw' := (writeChart_smooth L ℓ hb').restrict_scalars ℝ
  have hwp : ContDiffAt ℝ ∞ (writeChart L ℓ ∘ P) (readChart R ℓ a) := by
    rw [show readChart R ℓ a = b from read_write hR ℓ hb]
    exact hw'.comp b hp
  have hs : ContDiffAt ℝ ∞ F a :=
    hwp.comp a ((readChart_smooth R ℓ).restrict_scalars ℝ).contDiffAt
  have he : F ∘ writeChart L ℓ =ᶠ[𝓝 b] writeChart L ℓ ∘ P := by
    filter_upwards [(domain_open ι κ).mem_nhds hb] with x hx
    exact congrArg (writeChart L ℓ ∘ P) (read_write hR ℓ hx)
  have ha : F a = writeChart L ℓ (P b) := he.self_of_nhds
  have hd (w : Model ι κ) :
      fderiv ℝ F a (chartTangent L ℓ b w) = chartTangent L ℓ (P b) (fderiv ℝ P b w) := by
    have hc := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp b (hs.differentiableAt (by simp)) (hw.differentiableAt (by simp)),
      fderiv_comp b (hw'.differentiableAt (by simp)) (hp.differentiableAt (by simp))] at hc
    exact DFunLike.congr_fun hc w
  refine ⟨hs, ?_⟩
  intro X Y hX hY hX₀ hY₀
  obtain ⟨u, rfl⟩ := (familyVelocity_iff hL ℓ hb X).mp hX
  obtain ⟨v, rfl⟩ := (familyVelocity_iff hL ℓ hb Y).mp hY
  rw [chartTangent_parameter L ℓ hb] at hX₀ hY₀
  obtain ⟨hu, -, hf⟩ := hform u v hX₀ hY₀
  simp only [ha, hd]
  exact ⟨(familyVelocity_iff hL ℓ hb' _).mpr ⟨_, rfl⟩,
    (chartTangent_parameter L ℓ hb' _).trans hu, by simpa only [inducedForm_apply] using hf⟩

end Cutting.Degeneration.Transport

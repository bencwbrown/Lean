module

public import Cutting.Degeneration.SectionThrough
public import Cutting.Degeneration.ReducedTransport

/-!
# Section differentials split the joint quotient projections

All derivatives here use the original ambient coordinates of the level.
Although a projection is represented in an affine chart by a local
extension, the right inverse comes from a genuine section through the
chosen point, with values on the level. Thus every chart vector lifts
to a velocity in the level itself.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ} {c : ι → ℂ}

/-- In chart i the quotient projection has a smooth representative
and a smooth section through a whose differential is a right inverse. -/
def SplitProjectionAt (P : JointOrbit L ℓ d s ≃ₜ Projectivization ℂ (V (Option κ)))
    (a : levelAt L ℓ d s) (i : Option (Option κ)) : Prop :=
  let w := chartCoord i (P (jointMk a))
  ∃ (π : Ambient ι κ → Option κ → ℂ) (σ : (Option κ → ℂ) → levelAt L ℓ d s),
    ContDiffAt ℝ ∞ π a.val ∧
    (∀ᶠ b in 𝓝 a, π b.val = chartCoord i (P (jointMk b))) ∧
    (∀ x, ContDiffAt ℝ ∞ (fun y => (σ y).val) x) ∧
    (∀ x, P (jointMk (σ x)) = chartPoint i x) ∧ σ w = a ∧
    (fderiv ℝ π a.val).comp (fderiv ℝ (fun x => (σ x).val) w) =
      ContinuousLinearMap.id ℝ (Option κ → ℂ)

theorem HasChartSections.split {P : JointOrbit L ℓ d s ≃ₜ Projectivization ℂ (V (Option κ))}
    (hs : HasChartSections P) (a : levelAt L ℓ d s) (i : Option (Option κ))
    (hi : P (jointMk a) ∈ chartDomain i) {π : Ambient ι κ → Option κ → ℂ}
    (hπ : ContDiffAt ℝ ∞ π a.val)
    (he : ∀ᶠ b in 𝓝 a, π b.val = chartCoord i (P (jointMk b))) :
    SplitProjectionAt P a i := by
  obtain ⟨σ,hσ,hp,ha⟩ := hs.through a i hi
  let w := chartCoord i (P (jointMk a))
  refine ⟨π,σ,hπ,he,hσ,hp,ha,?_⟩
  have hw : σ w = a := ha
  have hc : ContinuousAt σ w :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hσ w).continuousAt
  have ht : Tendsto σ (𝓝 w) (𝓝 a) := by
    change Tendsto σ (𝓝 w) (𝓝 (σ w)) at hc
    rwa [hw] at hc
  have hid : (π ∘ fun x => (σ x).val) =ᶠ[𝓝 w] id := by
    filter_upwards [ht.eventually he] with x hx
    rw [Function.comp_apply, hx, hp, chartPoint, chartCoord_mk, dehom_chartLift, id_eq]
  have hd := hid.fderiv_eq (𝕜 := ℝ)
  have hπ' : DifferentiableAt ℝ π (σ w).val := by
    rw [hw]
    exact hπ.differentiableAt (by simp)
  rw [fderiv_comp w hπ' ((hσ w).differentiableAt (by simp)), fderiv_id] at hd
  rw [hw] at hd
  exact hd

variable [Nonempty ι]
variable (hL : Function.Injective L) (h : RegularLevel ℓ d) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)

/-- The ambient formula for the central projection in any chart. -/
def centralChart (hL : Function.Injective L) (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0)
    (i : Option (Option κ)) : Ambient ι κ → Option κ → ℂ :=
  projectCoord h hc i ∘ jointCoords hL

theorem centralChart_apply (i : Option (Option κ)) (a : levelAt L ℓ d 0) :
    centralChart hL h hc i a.val =
      chartCoord i (centralPresentation hL h haxis hc (jointMk a)) :=
  (projectCoord_mk h hc i (jointForget hL h haxis a)).symm

theorem centralChart_smooth (a : levelAt L ℓ d 0) (i : Option (Option κ))
    (hi : centralPresentation hL h haxis hc (jointMk a) ∈ chartDomain i) :
    ContDiffAt ℝ ∞ (centralChart hL h hc i) a.val := by
  have hz : (swapCoord i (radialProduct (Option κ) h.2 hc (jointCoords hL a.val))).1 ≠ 0 :=
    (mk_mem_chartDomain i _ (level_ne_zero (sub_pos.mpr h.1)
      (levelHomeo (Option κ) h hc (jointForget hL h haxis a)))).mp hi
  have hd : ContDiffAt ℝ ∞ (projectCoord h hc i) (jointCoords hL a.val) :=
    (dehom_contDiffAt i hz).comp _ (radialProduct (Option κ) h.2 hc).contDiff.contDiffAt
  exact hd.comp a.val (jointCoords_smooth hL).contDiffAt

theorem central_projection_split (a : levelAt L ℓ d 0) (i : Option (Option κ))
    (hi : centralPresentation hL h haxis hc (jointMk a) ∈ chartDomain i) :
    SplitProjectionAt (centralPresentation hL h haxis hc) a i :=
  (central_sections hL h haxis hc).split a i hi (centralChart_smooth hL h haxis hc a i hi)
    (Eventually.of_forall (centralChart_apply hL h haxis hc i))

theorem source_projection_split (a : levelAt L ℓ d 1) (i : Option (Option κ))
    (hi : sourcePresentation hL h haxis hc (jointMk a) ∈ chartDomain i) :
    SplitProjectionAt (sourcePresentation hL h haxis hc) a i := by
  obtain ⟨F,G,hf⟩ := regularEndpoint_symplectic hL h a
  have hd : ContDiffAt ℝ ∞ (centralChart hL h hc i) (F a.val) := by
    rw [hf.agrees.self_of_nhds]
    exact centralChart_smooth hL h haxis hc _ i hi
  apply (source_sections hL h haxis hc).split a i hi (hd.comp _ hf.forward.smooth.self_of_nhds)
  filter_upwards [hf.agrees] with b hb
  rw [Function.comp_apply, hb]
  exact centralChart_apply hL h haxis hc i _

end Cutting.Degeneration.Transport

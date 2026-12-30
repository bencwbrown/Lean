module

public import Cutting.Degeneration.StageReduction
public import Cutting.Degeneration.FibreSymplectic
public import Cutting.Degeneration.StageForm

/-!
# The reduced two-form on the regular part of the staged cut

On the original coordinates the form is the sum over the z and w
planes and the cutting line. Inserting the constant parameter and the
zero axis coordinates has no effect. This identifies the pullback of
the intrinsic form by its value on every smooth local lift.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000


open scoped Manifold
open Manifold

variable {V F : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

def stageLinear (κ : Type) [Fintype κ] :
    StageAmbient ι →L[ℝ] Ambient ι κ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (0,p.1.1,p.1.2,0,p.2)
    map_add' := by intros; simp [Prod.mk_add_mk]
    map_smul' := by intros; simp [Prod.smul_mk] }

def stageFlat (ι : Type) [Fintype ι] : StageAmbient ι [⋀^Fin 2]→L[ℝ] ℝ :=
  (flatForm ι (Fin 0)).compContinuousLinearMap (stageLinear (Fin 0))

theorem stageFlat_apply (u v : StageAmbient ι) :
    stageFlat ι ![u,v] =
      ((∑ i, planeDet (u.1.1 i) (v.1.1 i)) +
       (∑ i, planeDet (u.1.2 i) (v.1.2 i)) + planeDet u.2 v.2) / (2 * Real.pi) := by
  rw [stageFlat,comp_form_apply,flatForm_apply]
  simp [stageLinear,planeDet]

theorem stageFlat_eq (κ : Type) [Fintype κ] :
    (flatForm ι κ).compContinuousLinearMap (stageLinear κ) = stageFlat ι := by
  apply twoForm_ext
  intro u v
  rw [comp_form_apply,flatForm_apply,stageFlat_apply]
  simp [stageLinear,planeDet]

variable {n : ℕ} {L : Axis (Fin n) →L[ℂ] (ι → ℂ)}
  (e : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n))
  (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (normalMap W v i : ℂ))

theorem stageEmbed_form (p : V → originalLevel W lam d) (x : V)
    (hp : ContDiffAt ℝ ∞ (fun y => (p y).val) x) :
    liftForm (stageEmbed W e he lam d ∘ p) x =
      (stageFlat ι).compContinuousLinearMap (fderiv ℝ (fun y => (p y).val) x) := by
  have ht : HasFDerivAt (stageInsert (ι := ι) (Fin n)) (stageLinear (Fin n)) (p x).val := by
    have hc : stageInsert (ι := ι) (Fin n) =
        fun u => stageLinear (Fin n) u + (1,0,0,0,0) := by
      funext u
      simp [stageLinear,stageInsert,Prod.mk_add_mk]
    rw [hc]
    exact (stageLinear (Fin n)).hasFDerivAt.add_const _
  have hd := ht.comp x (hp.differentiableAt (by simp)).hasFDerivAt
  change (flatForm ι (Fin n)).compContinuousLinearMap
    (fderiv ℝ (stageInsert (Fin n) ∘ fun y => (p y).val) x) = _
  rw [hd.fderiv,← stageFlat_eq (Fin n)]
  rfl

variable {T : Set (StagedCut W lam d)} (B : OrbitAtlas (stageMk W) T F)

def StagedReduction :
    letI := B.charts
    TangentForm F T 2 → Prop := by
  let _ := B.charts
  exact fun α => ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → T)
    (x : V) (p : V → originalLevel W lam d), ContDiffAt ℝ ∞ (fun y => (p y).val) x →
      (∀ᶠ y in 𝓝 x, stageMk W (p y) = (f y).val) →
      plotPull α f x = (stageFlat ι).compContinuousLinearMap (fderiv ℝ (fun y => (p y).val) x)

theorem staged_unique :
    letI := B.charts
    ∀ α β, StagedReduction W B α → StagedReduction W B β → α = β := by
  let _ := B.charts
  let _ := B.manifold
  intro α β ha hb
  apply tangentForm_ext
  intro x
  obtain ⟨p,hp,hq⟩ := (B.chart _ (chart_mem_atlas F x)).lift _
    ((chartAt F x).map_source (mem_chart_source F x))
  exact (ha _ _ p hp hq).trans (hb _ _ p hp hq).symm

variable {A : Set (CutOrbit L (affineBalances (normalMap W) lam) d 1 (phaseMap W).ker)}

theorem staged_pullback (H : OrbitAtlas (cutMk (phaseMap W).ker) A F)
    (hr : H.IsReduction) :
    letI := B.charts
    letI := H.charts
    ∀ j : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) T A ∞,
      (∀ x, (j x).val = stagedCutHomeo W e he lam d x.val) →
        StagedReduction W B (tangentPull H.reducedForm j) := by
  let _ := B.charts
  let _ := B.manifold
  let _ := H.charts
  let _ := H.manifold
  intro j hj V _ _ f x p hp heq
  have hf := (B.smooth_iff f x).mpr ⟨p,hp,heq⟩
  have hq : ∀ᶠ y in 𝓝 x, cutMk (phaseMap W).ker (stageEmbed W e he lam d (p y)) =
      (j (f y)).val := by
    filter_upwards [heq] with y hy
    rw [← stagedCutHomeo_mk,hj,hy]
  have ht := hr.2.2.1 (j ∘ f) x (stageEmbed W e he lam d ∘ p)
    (stageInsert_smooth.contDiffAt.comp x hp) hq
  rw [← stageEmbed_form W e he p x hp,← ht]
  have hd := mfderiv_comp x (j.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  unfold plotPull tangentPull
  rw [hd]
  rfl

/-- In particular the comparison uniquely determines the reduced form
from the original coordinates and the staged quotient projection. -/
def StagedSymplectic (H : OrbitAtlas (cutMk (phaseMap W).ker) A F) : Prop :=
  letI := B.charts
  letI := H.charts
  letI := B.manifold
  ∃ j : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) T A ∞,
    (∀ x, (j x).val = stagedCutHomeo W e he lam d x.val) ∧
    TangentSymplectic (F := F) (tangentPull (F := F) H.reducedForm j) ∧
    StagedReduction W B (tangentPull H.reducedForm j) ∧
    (∃! α, StagedReduction W B α)

theorem staged_symplectic (H : OrbitAtlas (cutMk (phaseMap W).ker) A F)
    (hr : H.IsReduction) :
    ∃ B : OrbitAtlas (stageMk W) (stagedCutHomeo W e he lam d ⁻¹' A) F,
      StagedSymplectic W e he B H := by
  obtain ⟨B,j,hj⟩ := staged_regular W e he H
  let _ := B.charts
  let _ := B.manifold
  let _ := H.charts
  let _ := H.manifold
  have hp : StagedReduction W B (tangentPull (F := F) H.reducedForm j) :=
    staged_pullback (F := F) (T := stagedCutHomeo W e he lam d ⁻¹' A)
      (A := A) W e he B H hr j hj
  exact ⟨B,j,hj,hr.1.diffeomorph_pull j,hp,tangentPull (F := F) H.reducedForm j,hp,fun _ ha => staged_unique W B _ _ ha hp⟩

end Cutting.Degeneration.Transport

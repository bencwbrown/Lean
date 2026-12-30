module

public import Cutting.Degeneration.StageComparison
public import Cutting.Degeneration.OrbitAtlas
public import Cutting.Degeneration.SmoothEvaluation

/-!
# Smooth plots of the cut in stages

Lifting first through the circle quotient and then through the
hyperkähler quotient gives the same germs of plots as lifting directly
through the combined level. The insertion and projection of the extra
coordinates identify these with the plots of the simultaneous cut.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

def HyperLiftAt (f : V → HyperOrbit W lam) (x : V) : Prop :=
  ∃ p : V → hyperLevel W lam, ContDiffAt ℝ ∞ (fun y => (p y).val) x ∧
    ∀ᶠ y in 𝓝 x, hyperMk W (p y) = f y

def StagedLiftAt (f : V → StagedCut W lam d) (x : V) : Prop :=
  ∃ p : V → originalLevel W lam d, ContDiffAt ℝ ∞ (fun y => (p y).val) x ∧
    ∀ᶠ y in 𝓝 x, stageMk W (p y) = f y

/-- The cutting coordinate is a separate smooth function in the
first quotient. A lift of the other component automatically satisfies
the combined level equation wherever it represents the right class. -/
theorem stagedLiftAt_iff (f : V → StagedCut W lam d) (x : V) :
    StagedLiftAt W f x ↔
      ∃ q : V → rotatedLevel W lam d,
        HyperLiftAt W (fun y => (q y).val.1) x ∧
        ContDiffAt ℝ ∞ (fun y => (q y).val.2) x ∧
        ∀ᶠ y in 𝓝 x, secondStage W (q y) = f y := by
  classical
  constructor
  · rintro ⟨p,hp,heq⟩
    exact ⟨firstStage W ∘ p,⟨firstPair W ∘ p,hp.fst,Eventually.of_forall (fun _ => rfl)⟩,
      hp.snd,heq⟩
  rintro ⟨q,⟨p,hp,hpq⟩,hq,heq⟩
  let a (y : V) (h : hyperMk W (p y) = (q y).val.1) : originalLevel W lam d :=
    ⟨((p y).val,(q y).val.2),(originalLevel_iff W lam d _).mpr ⟨(p y).property,by
      rw [← rotationMoment_mk W (p y),h]
      exact (q y).property⟩⟩
  let b (y : V) :=
    if h : hyperMk W (p y) = (q y).val.1 then a y h else a x hpq.self_of_nhds
  refine ⟨b,(hp.prodMk hq).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hpq] with y hy
    simp only [b,dite_eq_left hy]
    rfl
  filter_upwards [hpq,heq] with y hy hy'
  have he : firstStage W (b y) = q y := by
    apply Subtype.ext
    simp only [b,dite_eq_left hy]
    exact Prod.ext hy rfl
  exact (congrArg (secondStage W) he).trans hy'

variable {κ : Type} [Fintype κ]
  {L : Axis κ →L[ℂ] (ι → ℂ)}
  (e : (σ → ℂ) ≃ₗ[ℂ] Axis κ)
  (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (normalMap W v i : ℂ))

theorem stagedCutHomeo_lift (f : V → StagedCut W lam d) (x : V) :
    StagedLiftAt W f x ↔
      ∃ q : V → cutLocus L (affineBalances (normalMap W) lam) d 1,
        ContDiffAt ℝ ∞ (fun y => (q y).val) x ∧
        ∀ᶠ y in 𝓝 x, cutMk (phaseMap W).ker (q y) = stagedCutHomeo W e he lam d (f y) := by
  constructor
  · rintro ⟨p,hp,heq⟩
    refine ⟨(stageEmbed W e he lam d) ∘ p,
      (stageInsert_smooth (κ := κ)).contDiffAt.comp x hp,?_⟩
    filter_upwards [heq] with y hy
    rw [Function.comp_apply,← hy,stagedCutHomeo_mk]
  · rintro ⟨q,hq,heq⟩
    refine ⟨(stageEmbed W e he lam d).symm ∘ q,stageForget_smooth.contDiffAt.comp x hq,?_⟩
    filter_upwards [heq] with y hy
    rw [Function.comp_apply,← stagedCutHomeo_symm_mk W e he,hy,Homeomorph.symm_apply_apply]

theorem stagedCutHomeo_orbitLift {A : Set (CutOrbit L
    (affineBalances (normalMap W) lam) d 1 (phaseMap W).ker)}
    (f : V → (stagedCutHomeo W e he lam d ⁻¹' A)) (x : V) :
    HasOrbitLift (stageMk W) f x ↔ HasOrbitLift (cutMk (phaseMap W).ker)
      (fun y => (⟨stagedCutHomeo W e he lam d (f y).val,(f y).property⟩ : A)) x :=
  stagedCutHomeo_lift W e he (fun y => (f y).val) x

theorem stagedCutHomeo_cutLiftAt {n : ℕ} {L : Axis (Fin n) →L[ℂ] (ι → ℂ)}
    (e : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n))
    (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (normalMap W v i : ℂ))
    (f : V → StagedCut W lam d) (x : V) :
    StagedLiftAt W f x ↔ CutLiftAt (phaseMap W).ker (stagedCutHomeo W e he lam d ∘ f) x :=
  stagedCutHomeo_lift W e he f x

end Cutting.Degeneration.Transport

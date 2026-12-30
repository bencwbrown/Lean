module

public import Cutting.Degeneration.OrbitTangent
public import Cutting.Degeneration.AtlasEndpoint

/-!
# Intrinsic symplectic comparison of the three regular quotients

The diffeomorphisms are the evaluation maps of the specified fibre.
Their pullback equalities compare sections on the source tangent spaces.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff Manifold
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {A : ι → Fin n → ℂ}
  {c : ι → ℂ} {R : (ι → ℂ) →L[ℂ] Axis (Fin n)} {t : ℝ}
variable {M : Type} [AddCommGroup M] {P : ι → ι → ℤ} {D : M →+ (ι → ℤ)} {lam : ι → ℤ}
  {E : Set (ι → ℝ)} {K : Subgroup (ι → Circle)}
variable {d : ℕ} {H : CutFrame L A c R}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}

variable {σ : Type} [Fintype σ] {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {W : σ → ι → ℤ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

section Reduction

variable {Q : Type} [TopologicalSpace Q] {Z : Set Q} {δ : ℝ}
  {π : cutLocus L E δ t → Q}

def OrbitAtlas.IsReduction (J : OrbitAtlas π Z F) : Prop :=
  letI := J.charts
  letI : IsManifold 𝓘(ℝ,F) ∞ Z := J.manifold
  TangentSymplectic J.reducedForm ∧
    ChartCoefficients J.reducedForm (orbitForm π) ∧
    J.Reduces J.reducedForm ∧ (∃! α : TangentForm F Z 2, J.Reduces α)

theorem SymplecticAtlas.isReduction {J : OrbitAtlas π Z F}
    (h : SymplecticAtlas J) (hr : J.Reduces J.reducedForm) :
    J.IsReduction :=
  ⟨h.intrinsic,h.coefficients,hr,J.unique_reduction hr⟩

end Reduction

/-- The same maps identify the topology and the symplectic forms. -/
structure FibreSymplectic {e : FibreComparison H D lam d E K t} (J : FibreAtlas e F) : Prop where
  compact : J.compact.IsReduction
  git : J.git.IsReduction
  proj : J.proj.IsReduction
  toGit : letI := J.compact.charts; letI := J.git.charts
    ∃ j : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) (regularCut L E d t K) e.gitRegular ∞,
      (∀ x, (j x).val = e.git x.val) ∧ tangentPull J.git.reducedForm j = J.compact.reducedForm
  toProj : letI := J.compact.charts; letI := J.proj.charts
    ∃ j : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) (regularCut L E d t K) e.regular ∞,
      (∀ x, (j x).val = e.proj x.val) ∧ tangentPull J.proj.reducedForm j = J.compact.reducedForm

theorem fibre_symplectic (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    {e : FibreComparison H (latticeMap W) lam d (affineBalances U lam) (phaseMap W).ker t}
    (J : FibreAtlas e F)
    (hp : ChartPullback J.compact J.proj e.restrictProj)
    (hg : ChartPullback J.compact J.git e.restrictGit) :
    FibreSymplectic J := by
  let _ := J.compact.charts
  let _ := J.git.charts
  let _ := J.proj.charts
  refine ⟨J.compactForm.isReduction (J.compact.reduces hw (fun _ _ h => h)
      (fun p => (cutMk_mem_regularCut _ p).mp)),
    J.gitForm.isReduction (J.git.reduces hw e.gitEval_eq e.regular_gitEval),
    J.projForm.isReduction (J.proj.reduces hw e.projEval_eq e.regular_projEval),?_,?_⟩
  · obtain ⟨j,hj⟩ := J.toGit
    have he : ⇑e.restrictGit = ⇑j := funext fun x => Subtype.ext (hj x).symm
    rw [he] at hg
    exact ⟨j,hj,hg.tangent (j.mdifferentiable (by simp))⟩
  obtain ⟨j,hj⟩ := J.toProj
  have he : ⇑e.restrictProj = ⇑j := funext fun x => Subtype.ext (hj x).symm
  rw [he] at hp
  exact ⟨j,hj,hp.tangent (j.mdifferentiable (by simp))⟩

end Cutting.Degeneration.Transport

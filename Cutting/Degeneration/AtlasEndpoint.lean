module

public import Cutting.Degeneration.FibreAtlas
public import Cutting.Degeneration.ChartTransport

/-!
# The regular endpoint map in quotient charts

The restrictions of the evaluation maps and the endpoint map satisfy
the Jacobian identity for the forms on the quotient manifolds.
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

namespace FibreComparison

variable (e : FibreComparison H D lam d E K t)

def restrictProj : regularCut L E d t K ≃ₜ e.regular :=
  (e.proj.symm.subtype (fun _ => Iff.rfl)).symm

def restrictGit : regularCut L E d t K ≃ₜ e.gitRegular :=
  (e.git.symm.subtype (fun _ => Iff.rfl)).symm

theorem regular_projEval (p) (hp : e.projEval p ∈ e.regular) :
    RegularLevel (balance p.val) d := by
  have he : e.proj (cutMk K p) = e.projEval p := e.proj_mk p
  change e.proj.symm (e.projEval p) ∈ regularCut L E d t K at hp
  rw [← he,Homeomorph.symm_apply_apply] at hp
  exact (cutMk_mem_regularCut K p).mp hp

theorem regular_gitEval (p) (hp : e.gitEval p ∈ e.gitRegular) :
    RegularLevel (balance p.val) d := by
  have he : e.git (cutMk K p) = e.gitEval p := e.git_mk p
  change e.git.symm (e.gitEval p) ∈ regularCut L E d t K at hp
  rw [← he,Homeomorph.symm_apply_apply] at hp
  exact (cutMk_mem_regularCut K p).mp hp

end FibreComparison

theorem chart_comparison (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (e : FibreComparison H (latticeMap W) lam d (affineBalances U lam) (phaseMap W).ker t)
    (hs : RegularComparison e) (J : FibreAtlas e F) :
    ChartPullback J.compact J.proj e.restrictProj ∧
    ChartPullback J.compact J.git e.restrictGit := by
  constructor
  · refine chart_pullback hw e.projEval_eq e.regular_projEval _ _ _
      e.restrictProj.continuous ?_
    intro f x hf
    refine ⟨?_,((hs (Subtype.val ∘ f) x (f x).property).forms hf).1⟩
    obtain ⟨p,hp,he⟩ := hf
    refine ⟨p,hp,?_⟩
    filter_upwards [he] with y hy
    exact (e.proj_mk (p y)).symm.trans (congrArg e.proj hy)
  refine chart_pullback hw e.gitEval_eq e.regular_gitEval _ _ _
    e.restrictGit.continuous ?_
  intro f x hf
  refine ⟨?_,((hs (Subtype.val ∘ f) x (f x).property).forms hf).2⟩
  obtain ⟨p,hp,he⟩ := hf
  refine ⟨p,hp,?_⟩
  filter_upwards [he] with y hy
  exact (e.git_mk (p y)).symm.trans (congrArg e.git hy)

theorem atlas_endpoint (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    {e₁ : FibreComparison H (latticeMap W) lam d (affineBalances U lam) (phaseMap W).ker 1}
    {e₀ : FibreComparison H (latticeMap W) lam d (affineBalances U lam) (phaseMap W).ker 0}
    {g : AnalyticCut A (latticeMap W) lam d 1 → AnalyticCut A (latticeMap W) lam d 0}
    (h : SymplecticProj e₁ e₀ g) (r : e₁.regular ≃ₜ e₀.regular)
    (hr : ∀ x, (r x).val = g x.val) (J₁ : FibreAtlas e₁ F) (J₀ : FibreAtlas e₀ F) :
    letI := J₁.proj.charts
    letI := J₀.proj.charts
    ∃ j : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) e₁.regular e₀.regular ∞,
      (∀ x, (j x).val = g x.val) ∧ ChartPullback J₁.proj J₀.proj j := by
  let _ := J₁.proj.charts
  let _ := J₀.proj.charts
  have hs (f : F → e₁.regular) (x : F) :
      (HasOrbitLift e₁.projEval f x ↔ HasOrbitLift e₀.projEval (r ∘ f) x) ∧
      (HasOrbitLift e₁.projEval f x →
        quotientForm e₀.projEval (Subtype.val ∘ r ∘ f) x =
          quotientForm e₁.projEval (Subtype.val ∘ f) x) := by
    have hv := h.plots (Subtype.val ∘ f) x (f x).property
    have ha : g ∘ Subtype.val ∘ f = Subtype.val ∘ r ∘ f := funext fun y => (hr (f y)).symm
    rw [ha] at hv
    rw [← J₁.proj.smooth_iff f x,← J₀.proj.smooth_iff (r ∘ f) x,
      J₁.ratios f x,J₀.ratios (r ∘ f) x]
    exact ⟨hv.1.symm,hv.2⟩
  obtain ⟨j,hj⟩ := J₁.proj.diffeomorph J₀.proj r (fun f x => (hs f x).1)
  refine ⟨j,fun x => by rw [hj,hr],?_⟩
  have he : (j : e₁.regular → e₀.regular) = r := funext hj
  rw [he]
  exact chart_pullback hw e₀.projEval_eq e₀.regular_projEval J₁.proj J₀.proj r r.continuous
    (fun f x hf => ⟨(hs f x).1.mp hf,(hs f x).2 hf⟩)

end Cutting.Degeneration.Transport

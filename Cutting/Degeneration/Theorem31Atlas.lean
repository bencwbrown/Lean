module

public import Cutting.Degeneration.Theorem31Symplectic
public import Cutting.Degeneration.CutAtlas
public import Cutting.Degeneration.AtlasEndpoint
public import Cutting.Degeneration.OrbitTopology
public import Cutting.Degeneration.OrbitSections

/-!
# Theorem 3.1 on the smooth regular quotients

All three presentations carry smooth quotient charts with compatible
symplectic forms. The endpoint diffeomorphism is the restriction of
the same continuous surjection on the whole analytic fibre.
-/

@[expose] public noncomputable section

open Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

variable {σ : Type} [Nonempty ι] [Fintype σ] [DecidableEq σ]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000 in
theorem theorem31_atlas
    (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) (d : ℕ) (hd : 0 < d)
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ C : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ C)
    (hnormal : ∀ i, ∃ v, U v i ≠ 0)
    (W : σ → ι → ℤ) (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
    (hgen : ∀ u : σ → ℤ, ∃ b : ι → ℤ, ∀ j, ∑ i, W j i * b i = u j)
    (hs : ∀ x : σ → ℝ, LinearIndependent ℝ
      (fun i : {i // U x i + (lam i : ℝ) = 0} => (LinearMap.proj i.val).comp U))
    (L : Axis (Fin n) →L[ℂ] (ι → ℂ))
    (e₀ : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n))
    (he₀ : ∀ v : σ → ℝ, ∀ i, L (e₀ (fun j => (v j : ℂ))) i = (U v i : ℂ))
    (hc : ∀ i, L (1,0) i ≠ 0) :
    let E := affineBalances U lam
    let K := (phaseMap W).ker
    let A := axisMatrix L
    let D := latticeMap W
    let V := CutModel σ (Fin n)
    ∃ R, ∃ C : CutFrame L A (L (1,0)) R,
    ∃ e : ∀ t : ℝ, FibreComparison C D lam d E K t,
    ∃ hL : Function.Injective L, ∃ F, ∃ H : CutFlow L E d F,
    ∃ f : CutOrbit L E d 1 K → CutOrbit L E d 0 K, CutTransport hL rfl hc K H f ∧
    ∃ g : AnalyticCut A D lam d 1 → AnalyticCut A D lam d 0,
      Continuous g ∧ Function.Surjective g ∧
      (∀ x, g ((e 1).proj (cutMk K x)) = (e 0).proj (cutMk K (H.toCentral hL rfl hc x))) ∧
      (∀ t, RegularComparison (e t)) ∧ SymplecticProj (e 1) (e 0) g ∧
      Module.finrank ℝ V = 4 * Fintype.card σ ∧
      (∀ t, (T2Space (regularCut L E d t K) ∧
          SecondCountableTopology (regularCut L E d t K)) ∧
        (T2Space (e t).gitRegular ∧ SecondCountableTopology (e t).gitRegular) ∧
        (T2Space (e t).regular ∧ SecondCountableTopology (e t).regular)) ∧
      ∃ J : ∀ t, FibreAtlas (e t) V,
        (∀ t, (J t).compact.HasSections ∧ (J t).git.HasSections ∧ (J t).proj.HasSections) ∧
        (∀ t, ChartPullback (J t).compact (J t).proj (e t).restrictProj ∧
          ChartPullback (J t).compact (J t).git (e t).restrictGit) ∧
        (letI := (J 1).proj.charts
         letI := (J 0).proj.charts
         ∃ j : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) (e 1).regular (e 0).regular ∞,
           (∀ x, (j x).val = g x.val) ∧ ChartPullback (J 1).proj (J 0).proj j) := by
  intro E K A D V
  obtain ⟨R,C,e,hL,F,H,f,hf,g,hg,ho,he,hcomp,hsp,⟨r,hr⟩,_⟩ :=
    theorem31_symplectic U lam d hd hne hbox hnormal W hw hgen hs L e₀ he₀ hc
  choose B hb using fun k : σ => hgen (fun j => if j = k then 1 else 0)
  have hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0 := fun j k => hb k j
  have hV : Module.finrank ℝ V = 2 * (Fintype.card σ + Fintype.card (Fin n) + 1) :=
    Module.finrank_fin_fun ℝ
  have hJ (t : ℝ) : Nonempty (FibreAtlas (e t) V) := by
    obtain ⟨J⟩ := regular_cut_atlas hw B hsplit hL lam d t
    exact fibre_atlas hw B hsplit hL hV (e t) J
  let J := fun t => (hJ t).some
  refine ⟨R,C,e,hL,F,H,f,hf,g,hg,ho,he,hcomp,hsp,?_,?_,J,?_,
    fun t => chart_comparison hw (e t) (hcomp t) (J t),atlas_endpoint hw hsp r hr (J 1) (J 0)⟩
  · rw [hV,Fintype.card_fin,arrangement_dimension e₀]
    omega
  · intro t
    exact ⟨regularCut_topology L E d t K (phaseMap_ker_closed W),
      (e t).regular_topology (phaseMap_ker_closed W)⟩
  intro t
  exact ⟨cut_sections (U := U) (lam := lam) (W := W) B hsplit hL (Homeomorph.refl (CutOrbit L E d t K))
      (fun _ => rfl) (fun p => (cutMk_mem_regularCut K p).mp) (J t).compact,
    cut_sections (U := U) (lam := lam) (W := W) B hsplit hL (e t).git (e t).git_mk (e t).regular_gitEval (J t).git,
    cut_sections (U := U) (lam := lam) (W := W) B hsplit hL (e t).proj (e t).proj_mk (e t).regular_projEval (J t).proj⟩

end Cutting.Degeneration.Transport

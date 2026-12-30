module

public import Cutting.Degeneration.OrbitTransfer
public import Cutting.Degeneration.OrbitSymplectic
public import Cutting.Degeneration.SymplecticProj

/-!
# Smooth structures on the regular GIT and Proj loci

We use the same moment level for the three projections. The atlas
on Proj has the smooth structure tested by ratios. The atlas on GIT
has the smooth structure tested by local semistable lifts.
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

def FibreComparison.gitRegular (e : FibreComparison H D lam d E K t) :
    Set (H.GIT D lam d t) := e.git.symm ⁻¹' regularCut L E d t K

/-- The two diffeomorphisms below are the previously constructed
evaluation maps restricted to the regular loci. -/
structure FibreAtlas (e : FibreComparison H D lam d E K t) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  compact : OrbitAtlas (cutMk K) (regularCut L E d t K) F
  git : OrbitAtlas e.gitEval e.gitRegular F
  proj : OrbitAtlas e.projEval e.regular F
  compactForm : SymplecticAtlas compact
  gitForm : SymplecticAtlas git
  projForm : SymplecticAtlas proj
  toGit : letI := compact.charts; letI := git.charts
    ∃ j : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) (regularCut L E d t K) e.gitRegular ∞,
      ∀ x, (j x).val = e.git x.val
  toProj : letI := compact.charts; letI := proj.charts
    ∃ j : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) (regularCut L E d t K) e.regular ∞,
      ∀ x, (j x).val = e.proj x.val
  git_smooth : letI := git.charts
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → e.gitRegular) (x : V),
      ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,F) ∞ f x ↔ H.gitLiftAt (Subtype.val ∘ f) x
  ratios : letI := proj.charts
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → e.regular) (x : V),
      ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,F) ∞ f x ↔ SmoothCutAt (Subtype.val ∘ f) x

section Evaluation

variable (e : FibreComparison H D lam d E K t) (hs : RegularComparison e)

include hs in
theorem smooth_proj_atlas (J : OrbitAtlas e.projEval e.regular F) (f : V → e.regular) (x : V) :
    letI := J.charts
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,F) ∞ f x ↔ SmoothCutAt (Subtype.val ∘ f) x := by
  let _ := J.charts
  let b := e.proj.symm ∘ Subtype.val ∘ f
  have he : e.proj ∘ b = Subtype.val ∘ f := funext fun y => e.proj.apply_symm_apply _
  have hh := (hs b x (f x).property).proj_smooth
  rw [he] at hh
  rw [J.smooth_iff,hh]
  have ha (y) (p : cutLocus L E d t) : e.projEval p = (f y).val ↔ cutMk K p = b y := by
    change e.projEval p = (f y).val ↔ cutMk K p = e.proj.symm (f y).val
    rw [e.proj.eq_symm_apply,e.proj_mk]; rfl
  simp only [HasOrbitLift,CutLiftAt,ha]

include hs in
theorem smooth_git_atlas (J : OrbitAtlas e.gitEval e.gitRegular F) (f : V → e.gitRegular)
    (x : V) :
    letI := J.charts
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,F) ∞ f x ↔ H.gitLiftAt (Subtype.val ∘ f) x := by
  let _ := J.charts
  let b := e.git.symm ∘ Subtype.val ∘ f
  have he : e.git ∘ b = Subtype.val ∘ f := funext fun y => e.git.apply_symm_apply _
  have hh := (hs b x (f x).property).git_smooth
  rw [he] at hh
  rw [J.smooth_iff,hh]
  have ha (y) (p : cutLocus L E d t) : e.gitEval p = (f y).val ↔ cutMk K p = b y := by
    change e.gitEval p = (f y).val ↔ cutMk K p = e.git.symm (f y).val
    rw [e.git.eq_symm_apply,e.git_mk]; rfl
  simp only [HasOrbitLift,CutLiftAt,ha]

end Evaluation

variable [DecidableEq σ] [FiniteDimensional ℝ F]

theorem fibre_atlas (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L)
    (hf : Module.finrank ℝ F = 2 * (Fintype.card σ + Fintype.card (Fin n) + 1))
    (e : FibreComparison H (latticeMap W) lam d (affineBalances U lam) (phaseMap W).ker t)
    (J : OrbitAtlas (cutMk (phaseMap W).ker)
      (regularCut L (affineBalances U lam) d t (phaseMap W).ker) F) :
    Nonempty (FibreAtlas e F) := by
  let G := (phaseMap W).ker
  have hs : RegularComparison e := fun f _ hr => regular_comparison hw B hsplit e f hr
  have hgit (u) : u ∈ regularCut L (affineBalances U lam) d t G ↔ e.git u ∈ e.gitRegular := by
    simp only [G,FibreComparison.gitRegular,mem_preimage,Homeomorph.symm_apply_apply]
  have hproj (u) : u ∈ regularCut L (affineBalances U lam) d t G ↔ e.proj u ∈ e.regular := by
    simp only [G,FibreComparison.regular,mem_preimage,Homeomorph.symm_apply_apply]
  have hg (p) : e.git (cutMk G p) = e.gitEval p := e.git_mk p
  have hp (p) : e.proj (cutMk G p) = e.projEval p := e.proj_mk p
  obtain ⟨Jg,jg⟩ := J.transfer e.git hg hgit
  obtain ⟨Jp,jp⟩ := J.transfer e.proj hp hproj
  have ho := isOpen_regularCut L (affineBalances U lam) d t G
  have hc := continuous_cutMk (L := L) (A := affineBalances U lam) (d := d) (s := t) G
  have hcg : Continuous e.gitEval := (e.git.continuous.comp hc).congr hg
  have hcp : Continuous e.projEval := (e.proj.continuous.comp hc).congr hp
  refine ⟨J,Jg,Jp,?_,?_,?_,jg,jp,fun f x => smooth_git_atlas e hs Jg f x,
    fun f x => smooth_proj_atlas e hs Jp f x⟩
  · exact symplectic_atlas hw B hsplit hL hf hc ho (fun _ _ h => h) (fun _ h => h) J
  · exact symplectic_atlas hw B hsplit hL hf hcg (ho.preimage e.git.symm.continuous)
      e.gitEval_eq (fun p h => (hgit _).mpr ((hg p).symm ▸ h)) Jg
  exact symplectic_atlas hw B hsplit hL hf hcp (ho.preimage e.proj.symm.continuous)
    e.projEval_eq (fun p h => (hproj _).mpr ((hp p).symm ▸ h)) Jp

end Cutting.Degeneration.Transport

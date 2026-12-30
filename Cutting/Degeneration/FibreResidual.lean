module

public import Cutting.Degeneration.ResidualSubmersion
public import Cutting.Degeneration.FibreAtlas

/-!
# The residual submersion in the three presentations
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

structure FibreResidual (hU : Function.Injective U)
    {e : FibreComparison H D lam d (affineBalances U lam) K t} (J : FibreAtlas e F) : Prop where
  compact : J.compact.Submersive (residualMoment lam hU K)
  git : J.git.Submersive (residualMoment lam hU K ∘ e.git.symm)
  proj : J.proj.Submersive (residualMoment lam hU K ∘ e.proj.symm)

theorem fibre_residual (hL : Function.Injective L) (hU : Function.Injective U)
    {e : FibreComparison H D lam d (affineBalances U lam) K t} (J : FibreAtlas e F) :
    FibreResidual hU J :=
  ⟨residual_submersion (π := cutMk K) hU
      (Homeomorph.refl (CutOrbit L (affineBalances U lam) d t K)) (fun _ => rfl) hL J.compact,
    residual_submersion (π := e.gitEval) hU e.git e.git_mk hL J.git,
    residual_submersion (π := e.projEval) hU e.proj e.proj_mk hL J.proj⟩

end Cutting.Degeneration.Transport

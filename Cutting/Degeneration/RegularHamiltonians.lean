module

public import Cutting.Degeneration.MomentBrackets

/-!
# Hamiltonians on the regular source

The split moment map is defined on the whole cut. On the regular
locus it is a smooth map of manifolds. Pairwise commutation holds
there, while surjectivity of the differential is asserted on the
smaller dense open set over the central open orbit.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff Manifold
open Manifold
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Nonempty ι] [Fintype σ] [DecidableEq σ] {n : ℕ}
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ}
variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {d : ℝ} {c : ι → ℂ}
variable {hL : Function.Injective L} {haxis : L (1,0) = c} {hc : ∀ i, c i ≠ 0}
variable {W : σ → ι → ℤ} (B : σ → ι → ℤ)
variable (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
  (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
variable {F : ℝ → cutLocus L (affineBalances U lam) d 1 → Ambient ι (Fin n)}
variable {H : CutFlow L (affineBalances U lam) d F}
variable {f : CutOrbit L (affineBalances U lam) d 1 (MonoidHom.ker (phaseMap W)) →
  CutOrbit L (affineBalances U lam) d 0 (MonoidHom.ker (phaseMap W))}
variable (h : CutTransport hL haxis hc (MonoidHom.ker (phaseMap W)) H f)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

local notation "Y" => regularCut L (affineBalances U lam) d 1 (MonoidHom.ker (phaseMap W))
local notation "𝓥" => 𝓘(ℝ,V)
local notation "𝓟" => ((σ → ℝ) × (Fin (n+1) → ℝ))
local notation "𝓚" => (MonoidHom.ker (phaseMap W))

variable (hU : Function.Injective U)

variable [FiniteDimensional ℝ V]

def RegularHamiltonians (hU : Function.Injective U)
    (f : CutOrbit L (affineBalances U lam) d 1 𝓚 → CutOrbit L (affineBalances U lam) d 0 𝓚)
    (J : OrbitAtlas (cutMk 𝓚) Y V) (hs : SymplecticAtlas J) : Prop :=
  letI := J.charts
  letI : IsManifold 𝓥 ∞ Y := J.manifold
  let m := regularMoments lam hU f
  let H := regularComponent lam hU f
  let X := fun i => hs.intrinsic.field (H i)
  ContMDiff 𝓥 𝓘(ℝ,𝓟) ∞ m ∧
    (∀ y : Y, y.val ∈ sourceInterior f → Function.Surjective (mfderiv 𝓥 𝓘(ℝ,𝓟) m y)) ∧
    (∀ i, ContMDiff 𝓥 𝓘(ℝ,ℝ) ∞ (H i) ∧
      ContMDiff 𝓥 ((𝓥).prod 𝓥) ∞ (fun y => Bundle.TotalSpace.mk' V y (X i y)) ∧
      ∀ (y : Y) (v : TangentSpace 𝓥 y),
        J.reducedForm y ![v,X i y] = mfderiv 𝓥 𝓘(ℝ,ℝ) (H i) y v) ∧
    ∀ i j y, hs.intrinsic.bracket (H i) (H j) y = 0

include h hw hsplit in
theorem CutTransport.regular_hamiltonians (J : OrbitAtlas (cutMk 𝓚) Y V) (hs : SymplecticAtlas J)
    (hv : Module.finrank ℝ V = 2 * (Fintype.card σ + Fintype.card (Fin n) + 1)) :
    RegularHamiltonians hU f J hs := by
  let _ := J.charts
  let _ : IsManifold 𝓥 ∞ Y := J.manifold
  refine ⟨h.moments_smooth B hw hsplit hU J,h.moments_onto B hw hsplit hU J,?_,?_⟩
  · intro i
    have hi := h.component_smooth B hw hsplit hU J i
    exact ⟨hi,hs.intrinsic.field_smooth _ hi,hs.intrinsic.field_second _⟩
  exact h.moment_bracket B hw hsplit hU hv J hs

end Cutting.Degeneration.Transport

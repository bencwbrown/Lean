module

public import Cutting.Degeneration.StageRotation
public import Cutting.Degeneration.OrbitTransfer
public import Cutting.Degeneration.CutCompact

/-!
# Restricting the orbifold to the regular residual locus

The compact comparison is already a homeomorphism on the entire
quotient. On any open part with an existing manifold atlas we get
the same smooth structure from the new charts, by a two-way lift
test. Compactness of the cut also follows before passing to orbits.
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
open Hopf Cutting.Hypertoric

variable {κ : Type} [Fintype κ] {L : Axis κ →L[ℂ] (ι → ℂ)}
  (e : (σ → ℂ) ≃ₗ[ℂ] Axis κ)
  (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (normalMap W v i : ℂ))
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Set (CutOrbit L (affineBalances (normalMap W) lam) d 1 (phaseMap W).ker)}

theorem staged_regular (H : OrbitAtlas (cutMk (phaseMap W).ker) A F) :
    let φ := stagedCutHomeo W e he lam d
    ∃ B : OrbitAtlas (stageMk W) (φ ⁻¹' A) F,
      letI := B.charts
      letI := H.charts
      ∃ j : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) (φ ⁻¹' A) A ∞, ∀ x, (j x).val = φ x.val := by
  intro φ
  let _ := H.charts
  let _ := H.manifold
  let i : (φ ⁻¹' A) ≃ₜ A := φ.subtype (fun _ => Iff.rfl)
  let _ := transportAtlas F i
  let j := transportDiffeomorph F i
  have hs {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (f : V → (φ ⁻¹' A)) (x : V) :
      ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,F) ∞ f x ↔ HasOrbitLift (stageMk W) f x := by
    rw [← j.contMDiffAt_diffeomorph_comp_iff (f := f) (x := x) (I' := 𝓘(ℝ,V)) le_rfl,
      H.smooth_iff]
    exact (stagedCutHomeo_orbitLift W e he f x).symm
  exact ⟨⟨transportAtlas F i,transport_isManifold F i,hs⟩,j,fun _ => rfl⟩

theorem staged_smooth_iff {T : Set (StagedCut W lam d)}
    (B : OrbitAtlas (stageMk W) T F) {p : originalLevel W lam d} {m : ℕ}
    (C : FiniteSlice (stageAction W) (originalLevel W lam d) p m)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → T) (x : V)
    (hx : (f x).val ∈ C.patch (stageMk W)) :
    letI := B.charts
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,F) ∞ f x ↔ HasOrbitLift (C.coordProj (stageMk W)) f x :=
  (B.smooth_iff _ _).trans (C.orbitLift_iff (stageAction_mem W) (stageMk_eq W) f x hx)

include he in
theorem stages_compact (hL : Function.Injective L)
    (hE : IsCompact (affineBalances (normalMap W) lam ∩ {ℓ | realSlack ℓ ≤ d})) :
    CompactSpace (originalLevel W lam d) ∧ CompactSpace (rotatedLevel W lam d) ∧
      CompactSpace (StagedCut W lam d) := by
  let _ := isCompact_iff_compactSpace.mp (cutLocus_compact_of_slack hL hE 1)
  let _ := (stageEmbed W e he lam d).symm.compactSpace
  have hf := firstStage_isOpenQuotientMap W (lam := lam) (d := d)
  have hg := stageMk_isOpenQuotientMap W (lam := lam) (d := d)
  exact ⟨inferInstance,hf.surjective.compactSpace hf.continuous,
    hg.surjective.compactSpace hg.continuous⟩

end Cutting.Degeneration.Transport

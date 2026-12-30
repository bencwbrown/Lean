module

public import Cutting.Degeneration.StagePullback
public import Cutting.Degeneration.Theorem31Geometric

/-!
# Theorem 3.1 on the cut obtained by reduction in stages

We take the hyperkähler quotient first. The second quotient is the
circle cut of this orbifold. The source of transport is identified
with that iterated quotient, with its finite isotropy, on all residual
levels. Its restriction to the regular locus preserves the reduced
two-form. The endpoint itself is only asserted to be continuous on
the entire cut.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff Manifold
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι σ : Type} [Fintype ι] [Nonempty ι] [Fintype σ] [DecidableEq σ] {n : ℕ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem theorem31_stages
    (W : σ → ι → ℤ) (lam : ι → ℤ) (P : PartIIData W lam)
    (hdim : Fintype.card σ = n+1)
    (hν : HyperDualRegular (normalMap W) lam)
    (d : ℕ) (hd : 0 < d) (hcut : RotationQuotientRegular (normalMap W) lam d) :
    let U := normalMap W
    let E := affineBalances U lam
    let K := (phaseMap W).ker
    let hi := P.injective
    let h := hν.cut_iff.mp hcut
    Nonempty (ReductionInStages W lam d) ∧
    CompactSpace (originalLevel W lam d) ∧ CompactSpace (rotatedLevel W lam d) ∧
    CompactSpace (StagedCut W lam d) ∧
    (∀ x, StageRegularValue W hi h x ↔ RegularLevel (fun i => U x i + (lam i : ℝ)) d) ∧
    ∃ L : Axis (Fin n) →L[ℂ] (ι → ℂ), ∃ e : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n),
    ∃ he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (U v i : ℂ),
    let φ := stagedCutHomeo W e he lam d
    let T := φ ⁻¹' regularCut L E d 1 K
    (∀ y, residualMoment lam hi K (φ y) = stagedResidualMoment W hi lam d y) ∧
    (∀ y, y ∈ T ↔ StageRegularValue W hi h (stagedResidualMoment W hi lam d y)) ∧
    ∃ hc : ∀ i, L (1,0) i ≠ 0, ∃ hL : Function.Injective L, ∃ F, ∃ H : CutFlow L E d F,
    ∃ f : CutOrbit L E d 1 K → CutOrbit L E d 0 K,
      CutTransport hL rfl hc K H f ∧
      Continuous (f ∘ φ) ∧ Function.Surjective (f ∘ φ) ∧
      (∀ y, (splitMoments lam hi f (φ y)).1 = stagedResidualMoment W hi lam d y) ∧
      Continuous (splitMoments lam hi f ∘ φ) ∧
      range (splitMoments lam hi f ∘ φ) = cutPolytope U lam d (n+1) ∧
      (∀ x, StageRegularValue W hi h x →
        let ℓ := fun i => U x i + (lam i : ℝ)
        RegularFamily L ℓ d ∧
        ∃ hr : RegularLevel ℓ d, RegularIntegrable hL hr rfl hc ∧
          (∀ a : levelAt L ℓ d 1,
            cutMomentMap L E d K (f (φ (stageMk W ((stageEmbed W e he lam d).symm
              (cutInclusion (A := E) ⟨x,rfl⟩ a))))) =
              (ℓ,reducedMoments hL hr rfl hc (jointMk a)))) ∧
      let V := CutModel σ (Fin n)
      ∃ J : OrbitAtlas (cutMk K) (regularCut L E d 1 K) V,
      ∃ B : OrbitAtlas (stageMk W) T V, StagedSymplectic W e he B J := by
  intro U E K hi h
  obtain ⟨_,hv,L,e,he,hc,_,_,_,hr,_,_,_,hL,F,H,f,hf,hb,hred,_,_,_,_,_,_,_,_,
    J,_,hform,_,hcont,himg,_⟩ := theorem31_geometric W lam P hdim hν d hd hcut
  have ha := affineBalances_compact U lam (d : ℝ) P.hne P.hbox
  obtain ⟨h₁,h₂,h₃⟩ := stages_compact W e he hL ha
  have hv' (x : σ → ℝ) : ResidualQuotientRegular hi lam d x ↔ StageRegularValue W hi h x :=
    stageChartRegular_iff W hi h x
  refine ⟨⟨reductionInStages W hi hν hcut⟩,h₁,h₂,h₃,fun x => (hv' x).symm.trans (hv x),
    L,e,he,?_⟩
  intro φ T
  have hm := stagedCutHomeo_residual W hi e he (lam := lam) (d := d)
  refine ⟨hm,?_,hc,hL,F,H,f,hf,hf.continuous.comp φ.continuous,
    hf.onto.comp φ.surjective,fun y => (hb (φ y)).trans (hm y),hcont.comp φ.continuous,
    ?_,?_,?_⟩
  · intro y
    exact (hr 1 (φ y)).trans (by rw [hm]; exact hv' _)
  · rw [range_comp,φ.surjective.range_eq,image_univ,himg]
  · intro x hx ℓ
    obtain ⟨h₄,h₅,h₆,h₇⟩ := hred x ((hv' x).mpr hx)
    refine ⟨h₄,h₅,h₆,fun a => ?_⟩
    dsimp only [φ]
    rw [stagedCutHomeo_mk,Homeomorph.apply_symm_apply]
    exact h₇ a
  intro V
  exact ⟨(J 1).compact,staged_symplectic W e he _ (hform 1).compact⟩

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.DenseTransport
public import Cutting.Degeneration.EffectivePhases

/-!
# The effective action on the open subset of the source

The homeomorphism over regular balances identifies the chosen open
sets. Conjugation gives one action on the whole of the source open set,
including paths along which the residual balance varies.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ} {c : ι → ℂ}
variable {K : Subgroup (ι → Circle)} {F : ℝ → cutLocus L A d 1 → Ambient ι κ}
variable {H : CutFlow L A d F} {f : CutOrbit L A d 1 K → CutOrbit L A d 0 K}
variable {hL : Function.Injective L} {haxis : L (1,0) = c} {hc : ∀ i, c i ≠ 0}


variable (e : sourceInterior f ≃ₜ centralOpenOrbit L A d K)

def sourceTurn (θ : EffectivePhases K κ) (x : sourceInterior f) : sourceInterior f :=
  e.symm (effectiveTurn K θ (e x))

theorem sourceTurn_one (x : sourceInterior f) : sourceTurn e 1 x = x := by
  rw [sourceTurn,effectiveTurn_one,e.symm_apply_apply]

theorem sourceTurn_mul (θ φ : EffectivePhases K κ) (x : sourceInterior f) :
    sourceTurn e (θ * φ) x = sourceTurn e θ (sourceTurn e φ x) := by
  rw [sourceTurn,effectiveTurn_mul,sourceTurn,sourceTurn,e.apply_symm_apply]

theorem continuous_sourceTurn :
    Continuous (fun z : EffectivePhases K κ × sourceInterior f => sourceTurn e z.1 z.2) :=
  e.symm.continuous.comp ((continuous_effectiveTurn K).comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd)))

theorem sourceTurn_free [Nonempty ι] (θ : EffectivePhases K κ) (x : sourceInterior f) :
    sourceTurn e θ x = x ↔ θ = 1 := by
  rw [sourceTurn,e.symm_apply_eq,effectiveTurn_free]

theorem sourceTurn_conjugate (he : ∀ x, (e x).val = f x.val)
    (θ : CentralPhases ι κ) (x : sourceInterior f) :
    f (sourceTurn e (QuotientGroup.mk θ.1,θ.2) x).val = centralTurnOrbit K θ (f x.val) := by
  rw [← he,sourceTurn,e.apply_symm_apply,effectiveTurn_mk,he]

theorem sourceTurn_moments (he : ∀ x, (e x).val = f x.val)
    (θ : EffectivePhases K κ) (x : sourceInterior f) :
    cutMomentMap L A d K (f (sourceTurn e θ x).val) = cutMomentMap L A d K (f x.val) := by
  obtain ⟨r,g⟩ := θ
  obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective r
  rw [sourceTurn_conjugate e he (s,g),cutMomentMap_centralTurnOrbit]

end Cutting.Degeneration.Transport

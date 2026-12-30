module

public import Cutting.Degeneration.SourceAction
public import Cutting.Degeneration.ResidualPhases
public import Cutting.Degeneration.CentralContraction
import Mathlib.Tactic.Ring

/-!
# Coordinate circles on the open source

Use an integral splitting to lift the residual torus to pair phases.
The auxiliary and transverse circles act on the remaining coordinates.
The last two identities identify the coordinate flows with the
one-parameter groups used to calculate Hamiltonian vector fields.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]
variable {W : σ → ι → ℤ} (B : σ → ι → ℤ)
  (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ}
variable {f : CutOrbit L A d 1 (phaseMap W).ker → CutOrbit L A d 0 (phaseMap W).ker}
  (e : sourceInterior f ≃ₜ centralOpenOrbit L A d (phaseMap W).ker)

def sourceTorus (θ : (σ → Circle) × (Option κ → Circle)) (x : sourceInterior f) :
    sourceInterior f :=
  sourceTurn e (residualPhases W B hsplit θ.1,θ.2) x

theorem sourceTorus_mk (θ : (σ → Circle) × (Option κ → Circle)) (x : sourceInterior f) :
    sourceTorus B hsplit e θ x = sourceTurn e (QuotientGroup.mk (phaseSection B θ.1),θ.2) x :=
  rfl

theorem sourceTorus_one (x : sourceInterior f) : sourceTorus B hsplit e 1 x = x := by
  change sourceTurn e (residualPhases W B hsplit 1,1) x = x
  rw [map_one]
  exact sourceTurn_one e x

theorem sourceTorus_mul (θ φ : (σ → Circle) × (Option κ → Circle)) (x : sourceInterior f) :
    sourceTorus B hsplit e (θ * φ) x = sourceTorus B hsplit e θ (sourceTorus B hsplit e φ x) := by
  simp only [sourceTorus, Prod.fst_mul, Prod.snd_mul, map_mul]
  exact sourceTurn_mul e (residualPhases W B hsplit θ.1,θ.2)
    (residualPhases W B hsplit φ.1,φ.2) x

theorem continuous_sourceTorus :
    Continuous (fun z : ((σ → Circle) × (Option κ → Circle)) × sourceInterior f =>
      sourceTorus B hsplit e z.1 z.2) :=
  (continuous_sourceTurn e).comp
    ((((residualPhases W B hsplit).continuous_toFun.comp continuous_fst.fst).prodMk
      continuous_fst.snd).prodMk continuous_snd)

theorem sourceTorus_free [Nonempty ι] (θ : (σ → Circle) × (Option κ → Circle))
    (x : sourceInterior f) : sourceTorus B hsplit e θ x = x ↔ θ = 1 := by
  constructor
  · intro h
    have he := (sourceTurn_free e (residualPhases W B hsplit θ.1,θ.2) x).mp h
    have hr := congrArg Prod.fst he
    have hg := congrArg Prod.snd he
    refine Prod.ext ((residualPhases W B hsplit).injective ?_) hg
    exact hr.trans (map_one (residualPhases W B hsplit)).symm
  · rintro rfl
    exact sourceTorus_one B hsplit e x

theorem sourceTorus_residual (k : σ) (t : ℝ) (x : sourceInterior f) :
    sourceTorus B hsplit e (Hopf.factor k (Circle.exp (2 * Real.pi * t)),1) x =
      sourceTurn e
        (QuotientGroup.mk (centralTime (κ := κ) (fun i => (B k i : ℝ)) 0 t).1,
          (centralTime (fun i => (B k i : ℝ)) 0 t).2) x := by
  rw [sourceTorus_mk]
  apply congrArg (fun θ => sourceTurn e θ x)
  refine Prod.ext (congrArg QuotientGroup.mk ?_) ?_
  · change phaseSection B (Hopf.factor k (Circle.exp (2 * Real.pi * t))) = _
    rw [phaseSection_factor]
    funext i
    change Circle.exp (2 * Real.pi * t) ^ B k i =
      Circle.exp (2 * Real.pi * (B k i : ℝ) * t)
    rw [← Circle.exp_intCast_mul]
    apply congrArg Circle.exp
    ring
  · funext j
    simp [centralTime]

theorem sourceTorus_tail [DecidableEq κ] (j : Option κ) (t : ℝ) (x : sourceInterior f) :
    sourceTorus B hsplit e (1,Hopf.factor j (Circle.exp (2 * Real.pi * t))) x =
      sourceTurn e
        (QuotientGroup.mk (centralTime (ι := ι) 0 (fun k => if k = j then 1 else 0) t).1,
          (centralTime (ι := ι) 0 (fun k => if k = j then 1 else 0) t).2) x := by
  rw [sourceTorus_mk]
  apply congrArg (fun θ => sourceTurn e θ x)
  refine Prod.ext (congrArg QuotientGroup.mk ?_) ?_
  · funext i
    simp [centralTime]
  · funext k
    by_cases h : k = j <;> simp [Hopf.factor,centralTime,h]

end Cutting.Degeneration.Transport

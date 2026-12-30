module

public import Cutting.Degeneration.MomentPairing

/-!
# Coordinate circles and their regular representatives

The transported one-parameter group through a representative preserves
its balance. On the open orbit its projection is exactly the coordinate
circle of the source torus corresponding to the chosen moment.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

section Representatives

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {L : Axis κ →L[ℂ] (ι → ℂ)} {d : ℝ} {A : Set (ι → ℝ)}

def rotatedRep (hL : Function.Injective L) (a : cutLocus L A d 1)
    (hr : RegularLevel (balance a.val) d) (r : ι → ℝ) (b : Option κ → ℝ) (t : ℝ) :
    cutLocus L A d 1 :=
  let x : regularLocus L d 1 := ⟨a.val,a.property.1,hr⟩
  regularRep (regularTurn hL d (centralTime r b t) x)
    ((regularTurn_balance hL d (centralTime r b t) x).symm ▸
      (show balance x.val ∈ A from a.property.2))

theorem rotatedRep_zero (hL : Function.Injective L) (a : cutLocus L A d 1)
    (hr : RegularLevel (balance a.val) d) (r : ι → ℝ) (b : Option κ → ℝ) :
    rotatedRep hL a hr r b 0 = a := by
  apply Subtype.ext
  change (regularTurn hL d (centralTime r b 0) ⟨a.val,a.property.1,hr⟩).val = a.val
  rw [centralTime_zero,regularTurn_one]

theorem rotatedRep_regular (hL : Function.Injective L) (a : cutLocus L A d 1)
    (hr : RegularLevel (balance a.val) d) (r : ι → ℝ) (b : Option κ → ℝ) (t : ℝ) :
    RegularLevel (balance (rotatedRep hL a hr r b t).val) d :=
  (regularTurn hL d (centralTime r b t) ⟨a.val,a.property.1,hr⟩).property.2

end Representatives

variable {σ : Type} [DecidableEq σ] {n : ℕ}

def momentPhase (k : σ ⊕ Fin (n+1)) (t : ℝ) :
    (σ → Circle) × (Option (Fin n) → Circle) :=
  match k with
  | .inl i => (Hopf.factor i (Circle.exp (2 * Real.pi * t)),1)
  | .inr j => (1,Hopf.factor (finSuccEquiv n j) (Circle.exp (2 * Real.pi * t)))

variable {ι : Type} [Fintype ι] [Fintype σ]
  {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ}
  {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {d : ℝ}
  {hL : Function.Injective L} {hU : Function.Injective U}
  {W B : σ → ι → ℤ}
  {hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0}
  {f : CutOrbit L (affineBalances U lam) d 1 (phaseMap W).ker →
    CutOrbit L (affineBalances U lam) d 0 (phaseMap W).ker}
  {e : sourceInterior f ≃ₜ centralOpenOrbit L (affineBalances U lam) d (phaseMap W).ker}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

theorem DenseHamiltonian.rotates (hD : DenseHamiltonian hL hU B hsplit e)
    (a : cutLocus L (affineBalances U lam) d 1) (hr : RegularLevel (balance a.val) d)
    (ha : cutMk (phaseMap W).ker a ∈ sourceInterior f) (k : σ ⊕ Fin (n+1)) (t : ℝ) :
    (sourceTorus B hsplit e (momentPhase k t) ⟨_,ha⟩).val =
      cutMk (phaseMap W).ker (rotatedRep hL a hr (generatorR B k) (generatorTail k) t) := by
  let x : regularLocus L d 1 := ⟨a.val,a.property.1,hr⟩
  let θ := centralTime (generatorR B k) (generatorTail k) t
  have hθ : sourceTorus B hsplit e (momentPhase k t) ⟨_,ha⟩ =
      sourceTurn e (QuotientGroup.mk θ.1,θ.2) ⟨_,ha⟩ := by
    cases k with
    | inl i => exact hD.residual i t _
    | inr j => exact hD.tail (finSuccEquiv n j) t _
  exact (congrArg Subtype.val hθ).trans (hD.lift θ x a.property.2 ha)

end Cutting.Degeneration.Transport

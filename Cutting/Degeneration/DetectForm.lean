module

public import Cutting.Degeneration.JointOrbit
public import Cutting.Degeneration.CentralReduction
import Mathlib.Tactic.FinCases

/-!
# Detecting the reduced form by smooth lifts

A section over an affine chart of the orbit space recovers the chart
form by pulling back the ambient pairing. Sections on all charts therefore
give uniqueness in the defining pullback identity of symplectic reduction.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Hopf

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ}

/-- The pullback identity for all smooth parametrisations of the joint
level, read in any chart containing the projected base point. -/
def Represents (P : JointOrbit L ℓ d s ≃ₜ Projectivization ℂ (V (Option κ)))
    (Ω : Option (Option κ) → (Option κ → ℂ) → (Option κ → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ (f : (Option κ → ℂ) → levelAt L ℓ d s) (x : Option κ → ℂ),
    ContDiffAt ℝ ∞ (fun y => (f y).val) x →
    ∀ i, P (jointMk (f x)) ∈ chartDomain i → ∀ u v : Option κ → ℂ,
    let p := fun y => (f y).val
    let w := fun y => chartCoord i (P (jointMk (f y)))
    flatForm ι κ ![fderiv ℝ p x u, fderiv ℝ p x v] =
      Ω i (w x) ![fderiv ℝ w x u, fderiv ℝ w x v]

variable {P : JointOrbit L ℓ d s ≃ₜ Projectivization ℂ (V (Option κ))}
  {Ω Ψ : Option (Option κ) → (Option κ → ℂ) → (Option κ → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}

/-- On a local section the projected coordinate map is the identity. -/
theorem Represents.section_pairing (hΩ : Represents P Ω)
    {i : Option (Option κ)} {f : (Option κ → ℂ) → levelAt L ℓ d s}
    (hs : ∀ x, P (jointMk (f x)) = chartPoint i x)
    {x : Option κ → ℂ} (hf : ContDiffAt ℝ ∞ (fun y => (f y).val) x)
    (u v : Option κ → ℂ) :
    flatForm ι κ ![fderiv ℝ (fun y => (f y).val) x u, fderiv ℝ (fun y => (f y).val) x v] =
      Ω i x ![u,v] := by
  have hi : P (jointMk (f x)) ∈ chartDomain i := by
    rw [hs x]
    exact (mk_mem_chartDomain i _ _).mpr (by simp)
  have hw : (fun y => chartCoord i (P (jointMk (f y)))) = id := by
    funext y
    rw [hs y, chartPoint, chartCoord_mk, dehom_chartLift]
    rfl
  have he := hΩ f x hf i hi u v
  dsimp only at he
  rw [hw, fderiv_id, hs x, chartPoint, chartCoord_mk, dehom_chartLift] at he
  exact he

/-- Smooth sections on an affine cover detect equality of two reduced
forms with the same pullback on the level. -/
theorem Represents.unique (hΩ : Represents P Ω) (hΨ : Represents P Ψ)
    (hs : ∀ i, ∃ f : (Option κ → ℂ) → levelAt L ℓ d s,
      (∀ x, ContDiffAt ℝ ∞ (fun y => (f y).val) x) ∧
      ∀ x, P (jointMk (f x)) = chartPoint i x) : Ω = Ψ := by
  funext i x
  obtain ⟨f,hf,he⟩ := hs i
  apply ContinuousAlternatingMap.ext
  intro b
  have hb : b = ![b 0, b 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hb]
  exact (hΩ.section_pairing he (hf x) _ _).symm.trans (hΨ.section_pairing he (hf x) _ _)

end Cutting.Degeneration.Transport

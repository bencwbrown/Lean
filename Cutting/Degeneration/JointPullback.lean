module

public import Cutting.Degeneration.JointProjection
public import Cutting.Degeneration.JointPairing
public import Cutting.Degeneration.CentralPullback

/-!
# Pullback of the reduced projective form to the full central level

The pair calculation removes the pair phases and retains the product
coordinate. The last circle calculation then identifies the pairing
on every smooth lift with the scaled Fubini–Study pairing.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
  {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ} {c : ι → ℂ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compute the pulled back form on any parametrisation of the full
joint level, including across the vanishing locus of the product. -/
theorem joint_pullback (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
    (f : E → levelAt L ℓ d 0) {x : E}
    (hf : ContDiffAt ℝ ∞ (fun y => (f y).val) x)
    (i : Option (Option κ))
    (hi : centralHomeo (Option κ) h hc (orbitMk (jointForget hL h haxis (f x))) ∈ chartDomain i)
    (u v : E) :
    let p := fun y => (f y).val
    let w := fun y => chartCoord i (centralHomeo (Option κ) h hc
      (orbitMk (jointForget hL h haxis (f y))))
    flatForm ι κ ![fderiv ℝ p x u, fderiv ℝ p x v] =
      (d - realSlack ℓ) * fsChart i (w x) ![fderiv ℝ w x u, fderiv ℝ w x v] := by
  intro p w
  let g := jointForget hL h haxis ∘ f
  have hg : ContDiffAt ℝ ∞ (fun y => (g y).val) x :=
    (jointCoords_smooth hL).contDiffAt.comp x hf
  have hp := joint_pairing (c := c) h.2 hf hg
    (Eventually.of_forall fun y => (f y).property.2.trans Complex.ofReal_zero)
    (Eventually.of_forall fun y => (f y).property.1.2.1)
    (Eventually.of_forall fun y => jointCoords_product hL haxis (f y))
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ _ => rfl) u v
  exact hp.trans (central_pullback h hc g hg i hi u v)

end Cutting.Degeneration.Transport

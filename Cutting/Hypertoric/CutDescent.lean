module

public import Cutting.Hypertoric.CutRestriction
public import Cutting.Hypertoric.ResidualProduct
public import Cutting.Hypertoric.ResidualRotation

/-!
# The two residual actions and the comparison Ψ_d

The ambient torus acts with the twist by the inverse lift of ν. Fibre
rotation acts on w and fixes y and the frame. Both pullbacks commute with
restriction, so the equivariance of homogenisation passes to the cut.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Multiplicative

variable {ι K Y ρ : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d : ℕ)

local notation "J" => momentIdeal g
local notation "U" => semistableOpen (momentIdeal g) iota lam
local notation "T" => Regular (cylinder (semistableOpen (momentIdeal g) iota lam))
local notation "S" => CutRegular (momentIdeal g) iota lam d
local notation "res" => cutRestrict (momentIdeal g) iota lam d
local notation "rot" => fun c => AlgHom.toLinearMap (rotationOpenPull iota lam g c)

/-- Pullback by an ambient lift of a residual point, on the character line. -/
def ambientCutPull (t : Multiplicative (ι → ℤ) →* Kˣ) : Module.End K S :=
  (t (ofAdd (-((1 : ℕ) • lam))) : K) •
    (cutPull J iota lam d _ (torus_scales J (AddMonoidHom.id _) t) 1).toLinearMap

/-- Residual rotation fixes y. The cutting pullback in `diagonalCutPull` scales it. -/
def residualRotationCutPull (c : Kˣ) : Module.End K S :=
  (cutPull J iota lam d _ (rotation_scales g c) 1).toLinearMap

theorem ambientCutPull_restrict (t : Multiplicative (ι → ℤ) →* Kˣ) (s : T) :
    ambientCutPull g iota lam d t (res s) = res (ambientProductPull J iota lam 1 t s) := by
  unfold ambientCutPull ambientProductPull
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  exact congrArg (fun a : S => (t (ofAdd (-((1 : ℕ) • lam))) : K) • a)
    (cutPull_restrict J iota lam d _ (torus_scales J (AddMonoidHom.id _) t) 1 s)

theorem residualRotationCutPull_restrict (c : Kˣ) (s : T) :
    residualRotationCutPull g iota lam d c (res s) =
      res (residualRotationProductPull g iota lam c s) :=
  cutPull_restrict J iota lam d _ (rotation_scales g c) 1 s

variable [Fintype ρ] [CharZero K] [(extendedIdeal (momentIdeal g)).IsPrime]
  {n : ℕ} (hg : LinearIndependent K g) (hdim : Fintype.card ι = Fintype.card ρ + n)
  (hsep : SeparatesWeights K Y)

include hg hdim hsep in
/-- The action on sections of the cut depends only on the residual point. -/
theorem ambientCutPull_congr (t u : Multiplicative (ι → ℤ) →* Kˣ)
    (htu : ∀ ℓ ∈ iota.ker, t (ofAdd ℓ) = u (ofAdd ℓ)) (s : cutSections g iota lam d 1) :
    ambientCutPull g iota lam d t s = ambientCutPull g iota lam d u s := by
  obtain ⟨a, rfl⟩ := restrictInvariant_surjective iota lam d hg hdim hsep s
  change ambientCutPull g iota lam d t (res a.val) = ambientCutPull g iota lam d u (res a.val)
  rw [ambientCutPull_restrict, ambientCutPull_restrict,
    ambientProductPull_congr J iota lam 1 t u hsep htu a.property.1]

/-- The composite in Part II, equation `eqn:Psi-d`. -/
def psiD : filteredSections g iota lam 1 d ≃ₗ[K] cutSections g iota lam d 1 :=
  (cutSectionEquiv g iota lam 1 d).trans (cutRestrictionEquiv iota lam d hg hdim hsep)

local notation "Ψ" => psiD g iota lam d hg hdim hsep

theorem psiD_apply (x : filteredSections g iota lam 1 d) :
    (Ψ x).val = res (cutSectionEquiv g iota lam 1 d x).val := rfl

theorem psiD_weight {i : ℤ} {x : Regular U} (hi : i ≤ (d : ℤ))
    (hx : x ∈ rotationSpace (descentSections J iota lam 1) (rot) i) :
    (Ψ ⟨x, mem_cutFiltration_of_weight _ _ _ hi hx⟩).val =
      res (cylinderPull U x * auxiliaryY g iota lam ^ ((d : ℤ) - i).toNat) := by
  rw [psiD_apply, cutSectionEquiv_weight g iota lam 1 d hi hx]

theorem psiD_ambient (t : Multiplicative (ι → ℤ) →* Kˣ) (x : filteredSections g iota lam 1 d) :
    (Ψ ⟨_, ambientOpenPull_filtered g iota lam hsep 1 d t x.property⟩).val =
      ambientCutPull g iota lam d t (Ψ x).val := by
  rw [psiD_apply, psiD_apply, cutSectionEquiv_ambient g iota lam hsep, ambientCutPull_restrict]

theorem psiD_rotation (c : Kˣ) (x : filteredSections g iota lam 1 d) :
    (Ψ ⟨_, rotationOpenPull_filtered g iota lam 1 d c x.property⟩).val =
      residualRotationCutPull g iota lam d c (Ψ x).val := by
  rw [psiD_apply, psiD_apply, cutSectionEquiv_rotation, residualRotationCutPull_restrict]

/-- To invert Ψ_d, first extend uniquely to the whole product and then
evaluate at y = 1. The slice need not lie in the joint open. -/
theorem psiD_inverse (s : cutSections g iota lam d 1) :
    ((Ψ).symm s).val =
      cylinderEval U 1 ((cutRestrictionEquiv iota lam d hg hdim hsep).symm s).val :=
  cutSectionEquiv_inverse g iota lam 1 d _

end Cutting.Hypertoric

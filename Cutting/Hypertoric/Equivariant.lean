module

public import Cutting.Hypertoric.PositiveRay
public import Cutting.Hypertoric.ResidualAction
public import Cutting.Hypertoric.Rotation

/-!
# Equivariance of the comparison

Use the structure sheaf pullbacks on the open. The inverse fibre character
appears for the ambient torus. Rotation leaves the line coordinate unchanged.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial Multiplicative

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J
local notation "U" => semistableOpen J iota lam
local notation "S" => Regular (semistableOpen J iota lam)
local notation "res" => restrictFibre J iota lam

section Residual

variable (m : ℕ) (t u : Multiplicative (ι → ℤ) →* Kˣ)

/-- The lift of the residual action to the presentation in degree m. -/
def ambientOpenPull : Module.End K S :=
  (t (ofAdd (-(m • lam))) : K) •
    (openPull J iota lam (torusPull J (AddMonoidHom.id _) t)
      (fun ℓ => ⟨_, torusPull_chart J (AddMonoidHom.id _) t ℓ⟩)).toLinearMap

theorem ambientOpenPull_restrict (a : Q) :
    ambientOpenPull J iota lam m t (res a) = res (ambientPull J lam m t a) := by
  rw [ambientPull_apply, map_smul]
  exact congrArg (fun x : S => (t (ofAdd (-(m • lam))) : K) • x)
    (openPull_restrict J iota lam (torusPull J (AddMonoidHom.id _) t)
      (fun ℓ => ⟨_, torusPull_chart J (AddMonoidHom.id _) t ℓ⟩) a)

variable (hsep : SeparatesWeights K Y) [(extendedIdeal J).IsPrime]

include hsep in
theorem ambientOpenPull_mem {s : S} (hs : s ∈ descentSections J iota lam m) :
    ambientOpenPull J iota lam m t s ∈ descentSections J iota lam m := by
  obtain ⟨a, ⟨ha, rfl⟩, _⟩ := extend_section J iota lam hsep m hs
  rw [ambientOpenPull_restrict]
  exact restrict_mem J iota lam hsep m (ambientPull_mem J iota lam m t ha)

include hsep in
/-- The pullback is independent of the lift of a residual torus element. -/
theorem ambientOpenPull_congr (htu : ∀ ℓ ∈ iota.ker, t (ofAdd ℓ) = u (ofAdd ℓ))
    {s : S} (hs : s ∈ descentSections J iota lam m) :
    ambientOpenPull J iota lam m t s = ambientOpenPull J iota lam m u s := by
  obtain ⟨a, ⟨ha, rfl⟩, _⟩ := extend_section J iota lam hsep m hs
  rw [ambientOpenPull_restrict, ambientOpenPull_restrict, ambientPull_congr J iota lam m t u htu ha]

theorem restrictionEquiv_ambient (a : semiInvariant J iota (m • iota lam)) :
    restrictionEquiv J iota lam hsep m
        ⟨ambientPull J lam m t a, ambientPull_mem J iota lam m t a.property⟩ =
      ⟨ambientOpenPull J iota lam m t (restrictionEquiv J iota lam hsep m a),
        ambientOpenPull_mem J iota lam m t hsep (restrictionEquiv J iota lam hsep m a).property⟩ :=
  Subtype.ext (ambientOpenPull_restrict J iota lam m t a.val).symm

end Residual

section FibreRotation

variable {ρ : Type*} (g : ρ → ι →₀ K) (c : Kˣ)
local notation "I" => momentIdeal g
local notation "O" => Regular (semistableOpen (momentIdeal g) iota lam)

/-- Rotation acts on regular sections by ordinary pullback. -/
def rotationOpenPull : O →ₐ[K] O :=
  openPull I iota lam (rotationPull g c)
    (fun ℓ => ⟨c ^ slack ℓ, by simpa using rotationPull_chartMonomial g c ℓ⟩)

theorem rotationOpenPull_restrict (a : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal I) :
    rotationOpenPull iota lam g c (restrictFibre I iota lam a) =
      restrictFibre I iota lam (rotationPull g c a) :=
  openPull_restrict I iota lam _ _ a

variable (hsep : SeparatesWeights K Y) [hp : (extendedIdeal (momentIdeal g)).IsPrime]

include hp hsep in
theorem rotationOpenPull_mem (m : ℕ) {s : O} (hs : s ∈ descentSections I iota lam m) :
    rotationOpenPull iota lam g c s ∈ descentSections I iota lam m := by
  obtain ⟨a, ⟨ha, rfl⟩, _⟩ := extend_section I iota lam hsep m hs
  rw [rotationOpenPull_restrict]
  exact restrict_mem I iota lam hsep m (rotationPull_mem g c iota _ ha)

theorem restrictionEquiv_rotation (m : ℕ) (a : semiInvariant I iota (m • iota lam)) :
    restrictionEquiv I iota lam hsep m
        ⟨rotationPull g c a, rotationPull_mem g c iota _ a.property⟩ =
      ⟨rotationOpenPull iota lam g c (restrictionEquiv I iota lam hsep m a),
        rotationOpenPull_mem iota lam g c hsep m (restrictionEquiv I iota lam hsep m a).property⟩ :=
  Subtype.ext (rotationOpenPull_restrict iota lam g c a.val).symm

/-- The same eigenvalue occurs on the two sides, in both directions. -/
theorem restriction_rotation_iff (m d : ℕ) (a : semiInvariant I iota (m • iota lam)) :
    rotationOpenPull iota lam g c (restrictionEquiv I iota lam hsep m a) =
        ((c : K) ^ d) • (restrictionEquiv I iota lam hsep m a).val ↔
      rotationPull g c a = ((c : K) ^ d) • a.val := by
  rw [restrictionEquiv_apply, rotationOpenPull_restrict,
    ← map_smul (restrictFibre I iota lam) ((c : K) ^ d) a.val]
  exact (restrict_injective I iota lam).eq_iff

end FibreRotation

end Cutting.Hypertoric

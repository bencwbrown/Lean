module

public import Cutting.Hypertoric.ResidualProduct

/-!
# Residual rotation after cutting

Rotating w alone fixes the auxiliary coordinate y. On the coefficient of
yʲ in a homogenised section of total weight d this gives the original
rotation character of weight d − j.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial

variable {ι K Y ρ : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (m d : ℕ) (c : Kˣ)

local notation "J" => momentIdeal g
local notation "B" => Regular (semistableOpen (momentIdeal g) iota lam)
local notation "T" => Regular (cylinder (semistableOpen (momentIdeal g) iota lam))
local notation "rot" => fun a => AlgHom.toLinearMap (rotationOpenPull iota lam g a)
local notation "extY" => polynomialSection (momentIdeal g) iota lam

/-- The residual rotation acts on the first factor of the product and fixes y. -/
def residualRotationProductPull : Module.End K T :=
  (productPull J iota lam (rotationPull g c)
    (fun ℓ => ⟨c ^ slack ℓ, by simpa using rotationPull_chartMonomial g c ℓ⟩) 1).toLinearMap

theorem residualRotationProductPull_polynomial (p : (B)[X]) :
    residualRotationProductPull g iota lam c (extY p) =
      extY (linePull (rotationOpenPull iota lam g c).toRingHom (algebraMap K B 1) p) :=
  productPull_polynomialSection J iota lam (rotationPull g c)
    (fun ℓ => ⟨c ^ slack ℓ, by simpa using rotationPull_chartMonomial g c ℓ⟩) 1 p

theorem rotationOpenPull_preserves_weight (i : ℤ) (x : B)
    (hx : x ∈ rotationSpace (descentSections J iota lam m) (rot) i) :
    (rotationOpenPull iota lam g c).toLinearMap x ∈
      rotationSpace (descentSections J iota lam m) (rot) i := by
  rw [hx.2 c]
  exact Submodule.smul_mem _ _ hx

theorem rotationOpenPull_filtered {x : B} (hx : x ∈ filteredSections g iota lam m d) :
    rotationOpenPull iota lam g c x ∈ filteredSections g iota lam m d :=
  cutFiltration_map_mem _ _ _ _ (rotationOpenPull_preserves_weight g iota lam m c) hx

variable [CharZero K] [(extendedIdeal (momentIdeal g)).IsPrime]

/-- Homogenisation intertwines the original rotation with residual rotation. -/
theorem cutSectionEquiv_rotation (x : filteredSections g iota lam m d) :
    (cutSectionEquiv g iota lam m d ⟨rotationOpenPull iota lam g c x,
        rotationOpenPull_filtered g iota lam m d c x.property⟩).val =
      residualRotationProductPull g iota lam c (cutSectionEquiv g iota lam m d x).val := by
  rw [cutSectionEquiv_apply, cutSectionEquiv_apply, residualRotationProductPull_polynomial]
  apply congrArg
  ext j
  rw [linePull_coeff_smul, one_pow, one_smul]
  exact invariantPolyEquiv_natural _ _ _ _ (rotationOpenPull_preserves_weight g iota lam m c)
    x _ rfl j

end Cutting.Hypertoric

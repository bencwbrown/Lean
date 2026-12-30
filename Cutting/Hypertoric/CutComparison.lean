module

public import Cutting.Hypertoric.InvariantSections
public import Cutting.Hypertoric.ProductKunneth
public import Mathlib.Algebra.CharZero.Infinite

/-!
# Homogenising a filtered section (Part II, Lemma 5.5)

For a section of the m-th power the auxiliary frame has weight −md.
The inverse to homogenisation is restriction to the slice y = 1. We first
work with a general frame of weight −h, then take h = md.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial TensorProduct

variable {ι K Y ρ : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "J" => momentIdeal g
local notation "U" => semistableOpen (momentIdeal g) iota lam
local notation "B" => Regular (semistableOpen (momentIdeal g) iota lam)
local notation "T" => Regular (cylinder (semistableOpen (momentIdeal g) iota lam))
local notation "rot" => fun c => AlgHom.toLinearMap (rotationOpenPull iota lam g c)
local notation "extY" => polynomialSection (momentIdeal g) iota lam

/-- The filtration on actual sections defined by the sum of rotation eigenspaces. -/
abbrev filteredSections (m h : ℕ) : Submodule K B :=
  cutFiltration (descentSections J iota lam m) (rot) h

/-- The coordinate y as a regular function on the product. -/
def auxiliaryY : T := cylinderMap U X

variable [CharZero K] [(extendedIdeal (momentIdeal g)).IsPrime]

/-- Homogenisation on the quotient presentation, for each tensor degree. -/
def cutSectionEquiv (m h : ℕ) :
    filteredSections g iota lam m h ≃ₗ[K] invariantSections g iota lam m h :=
  (invariantPolyEquiv (descentSections J iota lam m) (rot) h).trans
    (invariantSectionEquiv g iota lam m h)

theorem cutSectionEquiv_apply (m h : ℕ) (x : filteredSections g iota lam m h) :
    (cutSectionEquiv g iota lam m h x).val =
      extY (invariantPolyEquiv (descentSections J iota lam m) (rot) h x).val := rfl

/-- On a weight space this is the pure tensor sᵢ ⊗ y^(h−i) in the chosen frame. -/
theorem cutSectionEquiv_tmul (m h : ℕ) {i : ℤ} {x : B} (hi : i ≤ (h : ℤ))
    (hx : x ∈ rotationSpace (descentSections J iota lam m) (rot) i) :
    (cutSectionEquiv g iota lam m h
      ⟨x, mem_cutFiltration_of_weight _ _ _ hi hx⟩).val =
    (productKunneth J iota lam m
      ((⟨x, hx.1⟩ : descentSections J iota lam m) ⊗ₜ[K] ((X : K[X]) ^ ((h : ℤ) - i).toNat))).val := by
  rw [cutSectionEquiv_apply, invariantPolyEquiv_weight _ _ _ hi hx, productKunneth_tmul_X_pow]

theorem cutSectionEquiv_weight (m h : ℕ) {i : ℤ} {x : B} (hi : i ≤ (h : ℤ))
    (hx : x ∈ rotationSpace (descentSections J iota lam m) (rot) i) :
    (cutSectionEquiv g iota lam m h
      ⟨x, mem_cutFiltration_of_weight _ _ _ hi hx⟩).val =
      cylinderPull U x * auxiliaryY g iota lam ^ ((h : ℤ) - i).toNat := by
  rw [cutSectionEquiv_apply, invariantPolyEquiv_weight _ _ _ hi hx, ← C_mul_X_pow_eq_monomial]
  change cylinderMap U (C x * X ^ ((h : ℤ) - i).toNat) = _
  rw [map_mul, cylinderMap_C, map_pow]
  rfl

/-- The inverse is geometric restriction to the slice y = 1. -/
theorem cutSectionEquiv_inverse (m h : ℕ) (s : invariantSections g iota lam m h) :
    ((cutSectionEquiv g iota lam m h).symm s).val = cylinderEval U 1 s.val := by
  obtain ⟨x, rfl⟩ := (cutSectionEquiv g iota lam m h).surjective s
  rw [LinearEquiv.symm_apply_apply, cutSectionEquiv_apply]
  let e := invariantPolyEquiv (descentSections J iota lam m) (rot) h
  change x.val = cylinderEval U 1 (cylinderMap U (e x).val)
  rw [cylinderEval_map, map_one]
  exact (congrArg Subtype.val (e.symm_apply_apply x)).symm

/-- At level d in the m-th tensor power, the total weight is md. -/
def tensorCutEquiv (m d : ℕ) :
    filteredSections g iota lam m (m * d) ≃ₗ[K] invariantSections g iota lam m (m * d) :=
  cutSectionEquiv g iota lam m (m * d)

end Cutting.Hypertoric

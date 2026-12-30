module

public import Mathlib.AlgebraicGeometry.StructureSheaf

/-!
# Clearing denominators on an open of an affine integral scheme

A section on U can be written as a fraction on any nonempty principal
open contained in U. After clearing the denominator the equality holds
on all of U. This is the only geometric input to the chart argument.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open AlgebraicGeometry PrimeSpectrum TopologicalSpace Opposite CategoryTheory

variable {R : Type*} [CommRing R]

/-- Regular functions on an open subscheme of Spec R. -/
abbrev Regular (U : Opens (PrimeSpectrum R)) :=
  ↥((Spec.structureSheaf R).obj.obj (op U))

namespace Regular

variable {V U : Opens (PrimeSpectrum R)}

def restrict (h : V ≤ U) : Regular U →+* Regular V :=
  ((Spec.structureSheaf R).obj.map (homOfLE h).op).hom

@[simp] theorem restrict_algebraMap (h : V ≤ U) (a : R) :
    restrict h (algebraMap R _ a) = algebraMap R _ a := rfl

theorem pull_algebraMap (f : R →+* R) (h : U.carrier ⊆ PrimeSpectrum.comap f ⁻¹' U.carrier)
    (a : R) :
    StructureSheaf.comap f U U h (algebraMap R _ a) = algebraMap R _ (f a) := by
  apply Subtype.ext
  funext x
  rw [StructureSheaf.comap_apply]
  exact Localization.localRingHom_to_map _ _ _ _ _

variable [IsDomain R] {r : R}

theorem injective (hr : r ≠ 0) (h : basicOpen r ≤ U) :
    Function.Injective (algebraMap R (Regular U)) := by
  intro a b hab
  exact IsLocalization.injective (Regular (basicOpen r))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hr) (congrArg (restrict h) hab)

/-- A section is determined by its restriction to one nonempty chart. -/
theorem restrict_injective (hr : r ≠ 0) (h : basicOpen r ≤ U) :
    Function.Injective (restrict h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  apply Subtype.ext
  funext x
  obtain ⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩, hxq, hq : basicOpen q ≤ U⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open x.property U.isOpen
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hxq
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj q (restrict hq s)
  have h₁ : basicOpen (r * q) ≤ basicOpen r := by rw [basicOpen_mul]; exact inf_le_left
  have h₂ : basicOpen (r * q) ≤ basicOpen q := by rw [basicOpen_mul]; exact inf_le_right
  have hz : restrict h₂ (restrict hq s) = 0 := by
    change restrict h₁ (restrict h s) = 0
    rw [hs, map_zero]
  have ha0 : a = 0 := by
    apply injective (mul_ne_zero hr hq0) (le_refl _)
    have he := congrArg (restrict h₂) ha
    rw [map_mul, hz, zero_mul, restrict_algebraMap] at he
    rw [map_zero, he]
  have he : restrict hq s = 0 := by
    apply ((IsLocalization.Away.algebraMap_isUnit (S := Regular (basicOpen q)) q).pow n).mul_right_cancel
    rw [ha, ha0, map_zero, zero_mul]
  exact congrArg (fun z : Regular (basicOpen q) => z.val ⟨x.val, hxq⟩) he

theorem clear (hr : r ≠ 0) (h : basicOpen r ≤ U) (s : Regular U) :
    ∃ (n : ℕ) (a : R), algebraMap R (Regular U) (r ^ n) * s = algebraMap R _ a := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r (restrict h s)
  refine ⟨n, a, restrict_injective hr h ?_⟩
  rw [map_mul, restrict_algebraMap, restrict_algebraMap, map_pow, mul_comm, ha]

theorem cancel (hr : r ≠ 0) (h : basicOpen r ≤ U) (n : ℕ) {s s' : Regular U}
    (he : algebraMap R _ (r ^ n) * s = algebraMap R _ (r ^ n) * s') : s = s' := by
  apply restrict_injective hr h
  apply ((IsLocalization.Away.algebraMap_isUnit (S := Regular (basicOpen r)) r).pow n).mul_left_cancel
  have := congrArg (restrict h) he
  rwa [map_mul, map_mul, restrict_algebraMap, map_pow] at this

end Regular

end Cutting.Hypertoric

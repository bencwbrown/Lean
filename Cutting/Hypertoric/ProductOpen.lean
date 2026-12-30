module

public import Cutting.Hypertoric.RegularFunctions
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Adjoining the auxiliary affine line (Part II, Lemma 5.5)

The product of U with the affine line is the preimage of U under the
projection from Spec R[y] to Spec R. A polynomial in y with coefficients
regular on U gives a regular function on this product. Clearing one
common denominator on a nonempty chart proves injectivity.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial AlgebraicGeometry PrimeSpectrum TopologicalSpace

variable {R : Type*} [CommRing R] (U : Opens (PrimeSpectrum R))

/-- The whole product with the auxiliary affine line, before imposing any
semistability condition for the cutting action. -/
def cylinder : Opens (PrimeSpectrum R[X]) :=
  Opens.comap ⟨PrimeSpectrum.comap C, PrimeSpectrum.continuous_comap C⟩ U

theorem basicOpen_C_le_cylinder {r : R} (h : basicOpen r ≤ U) :
    basicOpen (C r) ≤ cylinder U := by
  intro x hx
  exact h (show PrimeSpectrum.comap C x ∈ basicOpen r from hx)

/-- A map covering a self-map of U preserves U × 𝔸¹. -/
theorem preserves_cylinder (f : R →+* R) (F : R[X] →+* R[X])
    (hf : U.carrier ⊆ PrimeSpectrum.comap f ⁻¹' U.carrier)
    (hF : ∀ a, F (C a) = C (f a)) :
    (cylinder U).carrier ⊆ PrimeSpectrum.comap F ⁻¹' (cylinder U).carrier := by
  intro x hx
  change PrimeSpectrum.comap C (PrimeSpectrum.comap F x) ∈ U
  have h : F.comp C = C.comp f := RingHom.ext hF
  rw [← PrimeSpectrum.comap_comp_apply, h, PrimeSpectrum.comap_comp_apply]
  exact hf hx

/-- Pullback along the projection U × 𝔸¹ → U. -/
def cylinderPull : Regular U →+* Regular (cylinder U) :=
  StructureSheaf.comap C U (cylinder U) (fun _ h => h)

@[simp] theorem cylinderPull_base (a : R) :
    cylinderPull U (algebraMap R _ a) = algebraMap R[X] _ (C a) := by
  apply Subtype.ext
  funext x
  exact (StructureSheaf.comap_apply C U (cylinder U) (fun _ h => h)
    (algebraMap R (Regular U) a) x).trans (Localization.localRingHom_to_map _ _ _ _ _)

/-- Pulling a section back from the base commutes with any product
self-map lying over a self-map of the base. -/
theorem cylinderPull_comap (f : R →+* R) (F : R[X] →+* R[X])
    (hf : U.carrier ⊆ PrimeSpectrum.comap f ⁻¹' U.carrier)
    (hF : ∀ a, F (C a) = C (f a)) (s : Regular U) :
    StructureSheaf.comap F (cylinder U) (cylinder U) (preserves_cylinder U f F hf hF)
        (cylinderPull U s) = cylinderPull U (StructureSheaf.comap f U U hf s) := by
  have h : F.comp C = C.comp f := RingHom.ext hF
  have h' : (StructureSheaf.comap F (cylinder U) (cylinder U)
        (preserves_cylinder U f F hf hF)).comp (cylinderPull U) =
      (cylinderPull U).comp (StructureSheaf.comap f U U hf) := by
    unfold cylinderPull
    rw [← StructureSheaf.comap_comp C F U (cylinder U) (cylinder U)
      (fun _ hx => hx) (fun _ hx => preserves_cylinder U f F hf hF hx),
      ← StructureSheaf.comap_comp f C U U (cylinder U) (fun _ hx => hf hx) (fun _ hx => hx)]
    congr 1
  exact DFunLike.congr_fun h' s

/-- The map sending ∑ sⱼ yʲ to the corresponding regular function on U × 𝔸¹. -/
def cylinderMap : (Regular U)[X] →+* Regular (cylinder U) :=
  eval₂RingHom (cylinderPull U) (algebraMap R[X] _ X)

@[simp] theorem cylinderMap_C (s : Regular U) :
    cylinderMap U (C s) = cylinderPull U s := eval₂_C _ _

@[simp] theorem cylinderMap_X :
    cylinderMap U X = algebraMap R[X] _ X := eval₂_X _ _

theorem cylinderMap_base (p : R[X]) :
    cylinderMap U (p.map (algebraMap R (Regular U))) = algebraMap R[X] _ p := by
  have h : (cylinderMap U).comp (mapRingHom (algebraMap R (Regular U))) =
      algebraMap R[X] (Regular (cylinder U)) := by
    apply Polynomial.ringHom_ext
    · intro a
      change cylinderMap U ((C a).map (algebraMap R (Regular U))) = _
      rw [map_C, cylinderMap_C, cylinderPull_base]
    · change cylinderMap U (X.map (algebraMap R (Regular U))) = _
      rw [map_X, cylinderMap_X]
  exact DFunLike.congr_fun h p

variable [IsDomain R] {r : R}

/-- A common denominator for all the coefficients of one polynomial. -/
theorem clearPolynomial (hr : r ≠ 0) (h : basicOpen r ≤ U) (p : (Regular U)[X]) :
    ∃ (n : ℕ) (a : R[X]), C (algebraMap R (Regular U) (r ^ n)) * p =
      a.map (algebraMap R (Regular U)) := by
  induction p using Polynomial.induction_on' with
  | monomial i s =>
    obtain ⟨n, a, ha⟩ := Regular.clear hr h s
    refine ⟨n, monomial i a, ?_⟩
    rw [C_mul_monomial, ha, map_monomial]
  | add p q hp hq =>
    obtain ⟨n, a, ha⟩ := hp
    obtain ⟨m, b, hb⟩ := hq
    refine ⟨n + m, C (r ^ m) * a + C (r ^ n) * b, ?_⟩
    rw [pow_add, map_mul, map_mul, mul_add, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, map_C, map_C, ← ha, ← hb, mul_assoc, mul_assoc, mul_left_comm]

theorem cylinderMap_injective (hr : r ≠ 0) (h : basicOpen r ≤ U) :
    Function.Injective (cylinderMap U) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  obtain ⟨n, a, ha⟩ := clearPolynomial U hr h p
  have ha0 : a = 0 := by
    apply Regular.injective (C_ne_zero.mpr hr) (basicOpen_C_le_cylinder U h)
    rw [← cylinderMap_base, ← ha, map_mul, hp, mul_zero, map_zero]
  ext i
  apply Regular.cancel hr h n
  rw [← coeff_C_mul, ha, ha0, Polynomial.map_zero, coeff_zero, mul_zero]

end Cutting.Hypertoric


module

public import Cutting.Hypertoric.ProductOpen
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Product pullback and the auxiliary exponent

A map acting by f on the base and y ↦ b y on the line pulls a coefficient
of yʲ back by f and multiplies it by bʲ. We check this formula for the map
on regular functions induced by the structure sheaf.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial AlgebraicGeometry PrimeSpectrum TopologicalSpace

variable {R : Type*} [CommRing R]

/-- Transform coefficients by f and scale the variable by b. -/
def linePull (f : R →+* R) (b : R) : R[X] →+* R[X] :=
  (compRingHom (C b * X)).comp (mapRingHom f)

theorem linePull_C (f : R →+* R) (b a : R) :
    linePull f b (C a) = C (f a) := by
  change ((C a).map f).comp (C b * X) = _
  rw [map_C, C_comp]

theorem linePull_X (f : R →+* R) (b : R) : linePull f b X = C b * X := by
  change (X.map f).comp (C b * X) = _
  rw [map_X, X_comp]

theorem linePull_coeff (f : R →+* R) (b : R) (p : R[X]) (j : ℕ) :
    (linePull f b p).coeff j = f (p.coeff j) * b ^ j := by
  change ((p.map f).comp (C b * X)).coeff j = _
  rw [comp_C_mul_X_coeff, coeff_map]

theorem linePull_coeff_smul {K : Type*} [Field K] [Algebra K R]
    (f : R →ₐ[K] R) (b : K) (p : R[X]) (j : ℕ) :
    (linePull f.toRingHom (algebraMap K R b) p).coeff j = b ^ j • f (p.coeff j) := by
  rw [linePull_coeff, ← map_pow, mul_comm, Algebra.smul_def]
  rfl

variable (U : Opens (PrimeSpectrum R)) (f : R →+* R)
  (hf : U.carrier ⊆ PrimeSpectrum.comap f ⁻¹' U.carrier) (b : R)

/-- Pullback on Γ(U × 𝔸¹) for this diagonal action. -/
def cylinderAction : Regular (cylinder U) →+* Regular (cylinder U) :=
  StructureSheaf.comap (linePull f b) (cylinder U) (cylinder U)
    (preserves_cylinder U f (linePull f b) hf (linePull_C f b))

theorem cylinderAction_map (p : (Regular U)[X]) :
    cylinderAction U f hf b (cylinderMap U p) =
      cylinderMap U (linePull (StructureSheaf.comap f U U hf)
        (algebraMap R (Regular U) b) p) := by
  have he : (cylinderAction U f hf b).comp (cylinderMap U) =
      (cylinderMap U).comp (linePull (StructureSheaf.comap f U U hf)
        (algebraMap R (Regular U) b)) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, cylinderMap_C, linePull_C, cylinderMap_C]
      exact cylinderPull_comap U f _ hf (linePull_C f b) a
    · rw [RingHom.comp_apply, RingHom.comp_apply, cylinderMap_X, linePull_X,
        map_mul, cylinderMap_C, cylinderPull_base, cylinderMap_X]
      unfold cylinderAction
      rw [Regular.pull_algebraMap, linePull_X, map_mul]
  exact DFunLike.congr_fun he p

end Cutting.Hypertoric

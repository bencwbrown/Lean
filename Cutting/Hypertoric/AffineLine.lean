module

public import Cutting.Hypertoric.ProductOpen
public import Cutting.Hypertoric.PolynomialValues

/-!
# The degree-zero Künneth map for the auxiliary affine line

A denominator on a nonempty principal chart of U can be chosen independently
of y. Evaluating on the slices y = c shows that it divides every coefficient
in Γ(U), so the polynomial splits into regular coefficients on U itself.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial AlgebraicGeometry PrimeSpectrum TopologicalSpace

variable {R : Type*} [CommRing R] (U : Opens (PrimeSpectrum R))

/-- The map x ↦ (x,c) takes U into the whole product. -/
theorem slice_mem (c : R) :
    U.carrier ⊆ PrimeSpectrum.comap (evalRingHom c) ⁻¹' (cylinder U).carrier := by
  intro x hx
  change PrimeSpectrum.comap C (PrimeSpectrum.comap (evalRingHom c) x) ∈ U
  have he : (evalRingHom c).comp C = RingHom.id R :=
    RingHom.ext fun _ => eval_C
  rwa [← PrimeSpectrum.comap_comp_apply, he, PrimeSpectrum.comap_id]

/-- Pullback to a constant slice of the auxiliary line. -/
def cylinderEval (c : R) : Regular (cylinder U) →+* Regular U :=
  StructureSheaf.comap (evalRingHom c) (cylinder U) U (slice_mem U c)

@[simp] theorem cylinderEval_base (c : R) (p : R[X]) :
    cylinderEval U c (algebraMap R[X] _ p) = algebraMap R (Regular U) (p.eval c) := by
  apply Subtype.ext
  funext x
  exact (StructureSheaf.comap_apply (evalRingHom c) (cylinder U) U (slice_mem U c)
    (algebraMap R[X] (Regular (cylinder U)) p) x).trans (Localization.localRingHom_to_map _ _ _ _ _)

/-- Evaluation at 1 will give the inverse to the invariant-section map. -/
theorem cylinderEval_map (c : R) (p : (Regular U)[X]) :
    cylinderEval U c (cylinderMap U p) = p.eval (algebraMap R _ c) := by
  have he : (cylinderEval U c).comp (cylinderMap U) =
      evalRingHom (algebraMap R (Regular U) c) := by
    apply Polynomial.ringHom_ext
    · intro s
      change cylinderEval U c (cylinderMap U (C s)) = eval _ (C s)
      rw [cylinderMap_C, eval_C]
      have h : (evalRingHom c).comp C = RingHom.id R :=
        RingHom.ext fun _ => eval_C
      have hc := StructureSheaf.comap_comp C (evalRingHom c) U (cylinder U) U
        (fun _ h => h) (fun _ h => slice_mem U c h)
      change ((cylinderEval U c).comp (cylinderPull U)) s = s
      unfold cylinderEval cylinderPull
      rw [← hc]
      have he : StructureSheaf.comap ((evalRingHom c).comp C) U U
          (fun _ hx => slice_mem U c hx) = RingHom.id _ := by
        convert StructureSheaf.comap_id' U using 1
        congr 1
      rw [he]
      rfl
    · change cylinderEval U c (cylinderMap U X) = eval _ X
      rw [cylinderMap_X, cylinderEval_base, eval_X, eval_X]
  exact DFunLike.congr_fun he p

variable (K : Type*) [Field K] [Infinite K] [Algebra K R] [IsDomain R] {r : R}

include K in
theorem cylinderMap_surjective (hr : r ≠ 0) (hle : basicOpen r ≤ U) :
    Function.Surjective (cylinderMap U) := by
  intro s
  have hC := C_ne_zero.mpr hr
  have hV := basicOpen_C_le_cylinder U hle
  obtain ⟨n, a, ha⟩ := Regular.clear hC hV s
  let _ : Algebra K (Regular U) := Algebra.compHom (Regular U) (algebraMap K R)
  let p := a.map (algebraMap R (Regular U))
  have hd : C (algebraMap R (Regular U) (r ^ n)) ∣ p := by
    apply C_dvd_of_dvd_eval K
    intro c
    refine ⟨cylinderEval U (algebraMap K R c) s, ?_⟩
    have h := congrArg (cylinderEval U (algebraMap K R c)) ha
    rw [map_mul, cylinderEval_base, cylinderEval_base, eval_pow, eval_C] at h
    change eval (algebraMap R (Regular U) (algebraMap K R c)) (a.map _) = _
    rw [eval_map, eval₂_at_apply]
    exact h.symm
  obtain ⟨q, hq⟩ := hd
  refine ⟨q, Regular.cancel hC hV n ?_⟩
  have he : cylinderMap U p = algebraMap R[X] _ a := cylinderMap_base U a
  rw [hq, map_mul, cylinderMap_C, cylinderPull_base, map_pow] at he
  rw [ha]
  exact he

/-- Every regular function on U × 𝔸¹ has a unique finite expansion in y. -/
def affineLineEquiv (hr : r ≠ 0) (hle : basicOpen r ≤ U) :
    (Regular U)[X] ≃+* Regular (cylinder U) :=
  RingEquiv.ofBijective (cylinderMap U)
    ⟨cylinderMap_injective U hr hle, cylinderMap_surjective U K hr hle⟩

end Cutting.Hypertoric

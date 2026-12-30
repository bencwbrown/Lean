module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.Flat.Basic

/-!
# Scalar extension inside a larger algebra

To identify a chart after base change, we embed it in the full localisation.
The larger algebra commutes with base change. Flatness preserves the
inclusion of the original chart, so only spanning needs to be checked
in the new chart.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace Cutting.Degeneration

variable {R S C D P Q : Type} [CommRing R] [CommRing S] [CommRing C] [CommRing D]
  [CommRing P] [CommRing Q] [Algebra R S] [Algebra R C] [Algebra S D]
  [Algebra R P] [Algebra S Q]

/-- Descend the pushout from the ambient algebras to the indicated submodules. -/
theorem flat_subalgebra_pushout [Module.Flat R S]
    (g : C →+* D) (hg : ∀ r, g (algebraMap R C r) = algebraMap S D (algebraMap R S r))
    (hs : ∀ x : D, x ∈ Submodule.span S (Set.range g))
    (i : C →ₗ[R] P) (hi : Function.Injective i) (j : D →ₗ[S] Q)
    (e : S ⊗[R] P ≃ₐ[S] Q) (he : ∀ c, e (1 ⊗ₜ[R] i c) = j (g c)) :
    IsPushout (CommRingCat.ofHom (algebraMap R C)) (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom g) (CommRingCat.ofHom (algebraMap S D)) := by
  let _ := Algebra.compHom D (algebraMap R S)
  let _ : IsScalarTower R S D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let k : C →ₐ[R] D := { g with commutes' := hg }
  let t : S ⊗[R] C →ₐ[S] D :=
    Algebra.TensorProduct.lift (Algebra.ofId S D) k (fun _ _ => Commute.all _ _)
  have ht (s : S) (c : C) : t (s ⊗ₜ[R] c) = s • g c := by
    rw [Algebra.smul_def]
    rfl
  have hcomm (x : S ⊗[R] C) : e (i.lTensor S x) = j (t x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul s c =>
      rw [LinearMap.lTensor_tmul, ht, map_smul, ← he, ← map_smul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hti : Function.Injective t := by
    intro x y h
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := S) i hi
    apply e.injective
    rw [hcomm, hcomm, h]
  have hts : Function.Surjective t := by
    intro y
    have hy := hs y
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨c, rfl⟩ := h
      exact ⟨1 ⊗ₜ[R] c, by rw [ht, one_smul]⟩
    | zero => exact ⟨0, map_zero t⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, map_add t _ _⟩
    | smul s _ _ ha =>
      obtain ⟨a, rfl⟩ := ha
      exact ⟨s • a, map_smul t _ _⟩
  let u := AlgEquiv.ofBijective t ⟨hti, hts⟩
  refine (CommRingCat.isPushout_tensorProduct R S C).flip.of_iso
    (.refl _) (.refl _) (.refl _) u.toCommRingCatIso (by simp) (by simp) ?_ ?_
  · ext c
    change t (1 ⊗ₜ[R] c) = g c
    rw [ht, one_smul]
  · ext s
    change t (s ⊗ₜ[R] (1 : C)) = algebraMap S D s
    rw [ht, map_one, Algebra.smul_def, mul_one]

end Cutting.Degeneration

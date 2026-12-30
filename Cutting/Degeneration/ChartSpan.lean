module

public import Cutting.Degeneration.RelativeProj
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Spanning projective charts after extension of scalars

Project a tensor expansion to the desired homogeneous piece. Every
numerator then becomes a sum of scalar multiples of images of numerators
of the same degree, so the denominator can be kept fixed.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open HomogeneousLocalization
namespace Cutting.Degeneration

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra S B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (g : 𝒜 →+*ᵍ ℬ)
  (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = g a)

include he in
/-- Homogeneous induction using scalar multiples and sums of the images of a single piece. -/
theorem baseChange_grade_induction (m : ℕ) (P : ℬ m → Prop)
    (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (s : S) (a : A) (h : a ∈ 𝒜 m), P (s • (⟨g a, g.map_mem h⟩ : ℬ m)))
    (x : B) (hx : x ∈ ℬ m) : P ⟨x, hx⟩ := by
  have h (z : S ⊗[R] A) : P (DirectSum.decompose ℬ (e z) m) := by
    induction z using TensorProduct.inductionOn with
    | add y z hy hz =>
      rw [map_add, DirectSum.decompose_add, DirectSum.add_apply]
      exact ha _ _ hy hz
    | tmul s a =>
      have hsa : e (s ⊗ₜ[R] a) = s • g a := by
        rw [← he, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsa, DirectSum.decompose_smul, DirectSum.smul_apply]
      have hga : DirectSum.decompose ℬ (g a) m =
          ⟨g (DirectSum.decompose 𝒜 a m), g.map_mem (DirectSum.decompose 𝒜 a m).property⟩ :=
        Subtype.ext g.map_directSumDecompose.symm
      rw [hga]
      exact hs s _ (DirectSum.decompose 𝒜 a m).property
  have hp := h (e.symm x)
  rw [AlgEquiv.apply_symm_apply] at hp
  exact (show DirectSum.decompose ℬ x m = ⟨x, hx⟩ from
    Subtype.ext (DirectSum.decompose_of_mem_same ℬ hx)) ▸ hp

include he in
theorem baseChange_irrelevant :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro i hi b hb
  apply baseChange_grade_induction g e he i
    (fun y => y.val ∈ (HomogeneousIdeal.irrelevant 𝒜).map g) _ _ b hb
  · exact fun _ _ h k => add_mem h k
  · intro s a ha
    change s • g a ∈ _
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem g.toRingHom
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi ha))

include he in
theorem baseChange_chart_span {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) :
    letI := (chartScalars ℬ (g f)).toAlgebra
    ∀ x : Away ℬ (g f), x ∈ Submodule.span S (Set.range (Away.map g f)) := by
  let _ := (chartScalars ℬ (g f)).toAlgebra
  intro x
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (g.map_mem hf) x
  let M := Submodule.span S (Set.range (Away.map g f))
  let q := fun y : ℬ (n • d) => Away.mk ℬ (g.map_mem hf) n y.val y.property
  apply baseChange_grade_induction g e he (n • d) (fun y => q y ∈ M) _ _ b hb
  · intro y z hy hz
    have hq : q (y + z) = q y + q z := by
      rw [ext_iff_val, val_add]
      simp [q, ← Localization.add_mk_self]
    rw [hq]
    exact M.add_mem hy hz
  · intro s a ha
    have hq : q (s • (⟨g a, g.map_mem ha⟩ : ℬ (n • d))) =
        chartScalars ℬ (g f) s * Away.map g f (Away.mk 𝒜 hf n a ha) := by
      rw [Away.map_mk, ext_iff_val, val_mul, val_chartScalars]
      change _ = Localization.mk (algebraMap S B s) (1 : Submonoid.powers (g f)) * _
      rw [Away.val_mk, Away.val_mk, Localization.mk_mul, one_mul, ← Algebra.smul_def]
      rfl
    rw [hq]
    have h : Away.map g f (Away.mk 𝒜 hf n a ha) ∈ M := Submodule.subset_span ⟨_, rfl⟩
    exact M.smul_mem s h

end Cutting.Degeneration

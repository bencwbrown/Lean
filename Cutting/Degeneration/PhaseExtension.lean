module

public import Cutting.Degeneration.TaggedMoment
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Extending phases from a lattice of active weights

Consistency on integer relations gives a character of the subgroup
spanned by the active weights. Divisibility of the circle extends it
to the whole weight lattice even when this subgroup is unsaturated.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration

variable {I J : Type} [Fintype I] [Fintype J]

private theorem circle_divisible : IsDivisibleBy (Additive Circle) ℕ := by
  constructor
  intro z n hn
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul : ℂ) (Nat.pos_of_ne_zero hn)
  have he : ‖u‖ = 1 := by
    have h : ‖u‖ ^ n = (1:ℝ) ^ n := by rw [← norm_pow,hu,Circle.norm_coe,one_pow]
    exact pow_left_inj₀ (norm_nonneg u) zero_le_one hn |>.mp h
  let w : Circle := ⟨u,mem_sphere_zero_iff_norm.2 he⟩
  have hw : w ^ n = z.toMul := Circle.ext (by rw [Circle.coe_pow]; exact hu)
  exact ⟨Additive.ofMul w, congrArg Additive.ofMul hw⟩

theorem phase_extension (W : J → I → ℤ) (r : I → Circle)
    (hr : ∀ v : I → ℤ, (∀ j, ∑ i, W j i * v i = 0) → ∏ i, r i ^ v i = 1) :
    ∃ u : J → Circle, ∀ i, (∏ j, u j ^ W j i) = r i := by
  classical
  let D : (I → ℤ) →ₗ[ℤ] (J → ℤ) :=
    { toFun := fun v j => ∑ i, W j i * v i
      map_add' := by intro v w; ext; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a v
        ext j
        simp [Finset.mul_sum, mul_left_comm] }
  let f : (I → ℤ) →ₗ[ℤ] Additive Circle :=
    (show (I → ℤ) →+ Additive Circle from
      { toFun := fun v => Additive.ofMul (∏ i, r i ^ v i)
        map_zero' := by simp
        map_add' := by intro v w; simp [zpow_add, Finset.prod_mul_distrib] }).toIntLinearMap
  have hk : LinearMap.ker D.rangeRestrict ≤ LinearMap.ker f := by
    intro v hv
    have hd : D v = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
    exact LinearMap.mem_ker.mpr (congrArg Additive.ofMul (hr v (congrFun hd)))
  have h : Function.Surjective D.rangeRestrict := by
    rintro ⟨y,v,rfl⟩
    exact ⟨v,rfl⟩
  let g := D.rangeRestrict.liftOfSurjective h ⟨f,hk⟩
  let := circle_divisible
  let := (Module.Baer.of_isDivisibleBy (Additive Circle)).injective
  obtain ⟨F,hF⟩ := Module.Injective.out (LinearMap.range D).subtype
    (LinearMap.range D).subtype_injective g
  have he (v : I → ℤ) : F (D v) = f v := by
    have h₁ : F (D v) = g (D.rangeRestrict v) := hF (D.rangeRestrict v)
    rw [h₁]
    exact LinearMap.equivOfSurjective_apply h hk
  refine ⟨fun j => (F (Pi.single j 1)).toMul,fun i => ?_⟩
  have hv : D (Pi.single i 1) = ∑ j, W j i • (Pi.single j 1 : J → ℤ) := by
    funext k
    simp [D,Pi.single_apply,Finset.sum_apply]
  have hi := he (Pi.single i 1)
  rw [hv,map_sum] at hi
  have hr' : f (Pi.single i 1) = Additive.ofMul (r i) := by
    change Additive.ofMul (∏ k, r k ^ (Pi.single i 1 : I → ℤ) k) = _
    simp [Pi.single_apply]
  rw [hr'] at hi
  have heq := congrArg Additive.toMul hi
  simp only [map_smul, toMul_sum, toMul_zsmul] at heq
  exact heq

end Cutting.Degeneration

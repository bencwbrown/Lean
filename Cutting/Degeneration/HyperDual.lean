module

public import Cutting.Degeneration.HyperRegular
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Restricting the hyperkähler moment map to the Lie algebra of K

The annihilator of the range of U is precisely the real kernel of
the weight matrix. Restriction to that kernel identifies the quotient
target of each moment component with the dual of the Lie algebra.
This continuous linear equivalence preserves regularity.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι]
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ}

open scoped Classical in
/-- Infinitesimal torus elements annihilating all residual weights. -/
def hyperLie (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) : Submodule ℝ (ι → ℝ) :=
  U.range.dualAnnihilator.comap (dotProductEquiv ℝ ι).toLinearMap

theorem hyperLie_iff {r : ι → ℝ} :
    r ∈ hyperLie U ↔ ∀ x, ∑ i, r i * U x i = 0 := by
  rw [hyperLie,Submodule.mem_comap,Submodule.mem_dualAnnihilator]
  constructor
  · exact fun h x => h _ (LinearMap.mem_range_self U x)
  · rintro h _ ⟨x,rfl⟩
    exact h x

/-- The same Lie algebra in the original cocharacter sequence. -/
theorem hyperLie_weights [Fintype σ] (W : σ → ι → ℤ)
    (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ)) {r : ι → ℝ} :
    r ∈ hyperLie U ↔ ∀ j, ∑ i, (W j i : ℝ) * r i = 0 := by
  classical
  rw [hyperLie_iff]
  constructor
  · intro h j
    simpa [hw,Pi.single_apply,mul_comm] using h (Pi.single j 1)
  · intro h x
    simp only [hw,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simpa [Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc] using
      congrArg (x j * ·) (h j)

open scoped Classical in
/-- Restriction of a weight on the ambient torus. -/
def hyperRestrict (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    (ι → ℝ) →ₗ[ℝ] (hyperLie U →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((hyperLie U).dualRestrict.comp (dotProductEquiv ℝ ι).toLinearMap)

theorem hyperRestrict_apply (y : ι → ℝ) (r : hyperLie U) :
    hyperRestrict U y r = ∑ i, y i * r.val i := rfl

theorem hyperRestrict_ker (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    (hyperRestrict U).ker = U.range := by
  classical
  ext y
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U.range y).mp
    intro φ hφ
    obtain ⟨r,rfl⟩ := (dotProductEquiv ℝ ι).surjective φ
    change r ⬝ᵥ y = 0
    rw [dotProduct_comm]
    exact DFunLike.congr_fun h (⟨r,hφ⟩ : hyperLie U)
  · rintro ⟨x,rfl⟩
    ext r
    change U x ⬝ᵥ r.val = 0
    rw [dotProduct_comm]
    exact hyperLie_iff.mp r.property x

theorem hyperRestrict_surjective (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    Function.Surjective (hyperRestrict U) := by
  classical
  exact LinearMap.toContinuousLinearMap.surjective.comp
    ((Subspace.dualRestrict_surjective (W := hyperLie U)).comp (dotProductEquiv ℝ ι).surjective)

/-- First isomorphism theorem with a prescribed kernel. -/
def quotientTargetEquiv {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    (S : Submodule ℝ V) (A : V →ₗ[ℝ] F) (h : A.ker = S) (hs : Function.Surjective A) :
    (V ⧸ S) ≃L[ℝ] F := by
  let _ : IsClosed (S : Set V) := S.isClosed_of_finiteDimensional
  let e := Submodule.quotEquivOfEq S A.ker h.symm
  let f := A.quotKerEquivOfSurjective hs
  exact (e.trans f).toContinuousLinearEquiv

/-- Canonical continuous identification of the quotient target with
the dual of the kernel, independent of any splitting. -/
def hyperDualEquiv (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    ((ι → ℝ) ⧸ U.range) ≃L[ℝ] (hyperLie U →L[ℝ] ℝ) :=
  quotientTargetEquiv (F := hyperLie U →L[ℝ] ℝ) U.range (hyperRestrict U) (hyperRestrict_ker U) (hyperRestrict_surjective U)

theorem hyperDualEquiv_mk (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (y : ι → ℝ) :
    hyperDualEquiv U (U.range.mkQ y) = hyperRestrict U y := rfl

/-- Part II's moment map evaluated on the Lie algebra of K, keeping
the two components of its complex moment real. -/
def hyperDualMoment (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (p : (ι → ℂ) × (ι → ℂ)) :=
  (hyperRestrict U (fun i => coordMoment (p.1 i) - coordMoment (p.2 i)),
   hyperRestrict U (fun i => (p.1 i * p.2 i).re),
   hyperRestrict U (fun i => (p.1 i * p.2 i).im))

def HyperDualRegular (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) : Prop :=
  ∀ p, hyperDualMoment U p = (hyperRestrict U (fun i => (lam i : ℝ)),0,0) →
    Function.Surjective (fderiv ℝ (hyperDualMoment U) p)

private theorem comp_surjective_deriv {A B C : Type}
    [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]
    [AddCommGroup B] [Module ℝ B] [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousSMul ℝ B]
    [AddCommGroup C] [Module ℝ C] [TopologicalSpace C] [IsTopologicalAddGroup C] [ContinuousSMul ℝ C]
    [T2Space C] (e : B ≃L[ℝ] C) (f : A → B) (p : A) (hf : DifferentiableAt ℝ f p) :
    Function.Surjective (fderiv ℝ (e ∘ f) p) ↔ Function.Surjective (fderiv ℝ f p) := by
  have hd := (e.toContinuousLinearMap.hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  erw [hd]
  exact Equiv.comp_surjective (fderiv ℝ f p) e.toEquiv

/-- Changing the target by restriction carries both the value and
the surjectivity test to their quotient formulations. -/
theorem hyperDualRegular_iff : HyperDualRegular U lam ↔ HyperRegular U lam := by
  let _ : IsClosed (U.range : Set (ι → ℝ)) := U.range.isClosed_of_finiteDimensional
  let e := hyperDualEquiv U
  let E := e.prodCongr (e.prodCongr e)
  have hm : hyperDualMoment U = E ∘ hyperMoment U := rfl
  have ht : (hyperRestrict U (fun i => (lam i : ℝ)),0,0) =
      E (U.range.mkQ (fun i => (lam i : ℝ)),0,0) := by
    change (_,_,_) = (e _, e 0, e 0)
    rw [map_zero]
    rfl
  unfold HyperDualRegular HyperRegular
  refine forall_congr' fun p => ?_
  rw [hm,ht,Function.comp_apply,E.injective.eq_iff]
  refine imp_congr_right fun _ => ?_
  exact comp_surjective_deriv (C := (hyperLie U →L[ℝ] ℝ) ×
    (hyperLie U →L[ℝ] ℝ) × (hyperLie U →L[ℝ] ℝ)) E (hyperMoment U) p (hyperMoment_differentiable U p)

end Cutting.Degeneration.Transport

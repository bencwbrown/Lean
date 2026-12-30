module

public import Cutting.Degeneration.AffineBalances
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# From the normal vectors and the base region to the coordinate data

The columns of W are the primitive integral normals. Primitivity means
that some integral linear functional takes the value one on the column.
Generation is a separate condition on the full collection of normals.
Here we only need a point of the base region, so nonempty interior may
be weakened to nonemptiness.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype σ]

/-- The dual of the map sending the standard basis to the normals. -/
def normalMap (W : σ → ι → ℤ) : (σ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := ∑ j, x j * (W j i : ℝ)
  map_add' := by intro x y; funext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intro t x; funext i; simp [Finset.mul_sum, mul_assoc]

theorem normalMap_apply (W : σ → ι → ℤ) (x : σ → ℝ) (i : ι) :
    normalMap W x i = ∑ j, x j * (W j i : ℝ) := rfl

def baseRegion (W : σ → ι → ℤ) (lam : ι → ℤ) : Set (σ → ℝ) :=
  {x | ∀ i, 0 ≤ normalMap W x i + (lam i : ℝ)}

/-- The lattice and polytope hypotheses, independent of regularity and
of the choice of cut level. -/
structure PartIIData (W : σ → ι → ℤ) (lam : ι → ℤ) : Prop where
  primitive : ∀ i, ∃ f : (σ → ℤ) →ₗ[ℤ] ℤ, f (fun j => W j i) = 1
  span : Submodule.span ℤ (Set.range (fun i j => W j i)) = ⊤
  bounded : Bornology.IsBounded (baseRegion W lam)
  nonempty : (baseRegion W lam).Nonempty

namespace PartIIData

variable {W : σ → ι → ℤ} {lam : ι → ℤ} (h : PartIIData W lam)

include h

theorem hne : ∃ p, ∀ i, 0 ≤ normalMap W p i + (lam i : ℝ) := h.nonempty

theorem hbox : ∃ C : ℝ, ∀ p, (∀ i, 0 ≤ normalMap W p i + (lam i : ℝ)) →
    ∀ j, |p j| ≤ C := by
  obtain ⟨C, hC⟩ := h.bounded.exists_norm_le
  refine ⟨C, fun p hp j => ?_⟩
  exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm p j).trans (hC p hp))

theorem hnormal : ∀ i, ∃ v, normalMap W v i ≠ 0 := by
  classical
  intro i
  obtain ⟨f, hf⟩ := h.primitive i
  have hn : (fun j => W j i) ≠ 0 := by
    intro hz
    simp [hz] at hf
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  refine ⟨Pi.single j 1, ?_⟩
  simpa [normalMap_apply, Pi.single_apply] using hj

theorem hgen [Fintype ι] :
    ∀ u : σ → ℤ, ∃ b : ι → ℤ, ∀ j, ∑ i, W j i * b i = u j := by
  intro u
  obtain ⟨b, hb⟩ := (Submodule.top_le_span_range_iff_forall_exists_fun ℤ).mp h.span.ge u
  exact ⟨b, fun j => by simpa [Finset.sum_apply, mul_comm] using congrFun hb j⟩

end PartIIData

end Cutting.Degeneration.Transport

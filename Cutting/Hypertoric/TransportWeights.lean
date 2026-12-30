module

public import Cutting.Hypertoric.ResidualWeights
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Transporting the residual decomposition

Suppose a comparison identifies each polynomial weight space with a subspace
of the target. Compatibility on individual vectors shows that *addition*
of those subspaces gives an isomorphism. The bases then assemble by taking
the union over the finite support.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

variable {K X M : Type*} [Field K] [AddCommGroup M] [Module K M]

section Transport

variable {Y ι : Type*} [AddCommGroup X] [AddCommGroup Y] [Fintype ι]
  (π : X →+ (ι → ℤ)) (iota : (ι → ℤ) →+ Y)
  (hπ : Function.Injective π) (hex : π.range = iota.ker)
  (lam : ι → ℤ) (d : ℕ) (J : Ideal (MvPolynomial ι K))
  (hs : {x | slack (lam + π x) ≤ d}.Finite) (V : X → Submodule K M)
  (e : filteredSemiInvariant J iota lam d ≃ₗ[K] M)
  (f : ∀ x, filteredWeight J (lam + π x) d ≃ₗ[K] V x)
  (hcompat : ∀ x (v : filteredWeight J (lam + π x) d) (w : filteredSemiInvariant J iota lam d),
    v.val = w.val → (f x v).val = e w)

include hπ hex e f hcompat in
/-- Every element of the target is a unique sum of vectors of the specified weights. -/
theorem combineWeights_bijective : Function.Bijective (combineWeights V hs) := by
  let W := fun x => filteredWeight J (lam + π x) d
  let D := residualDecomposition π iota hπ hex lam d J hs
  let F := LinearEquiv.piCongrRight (fun x : ↥hs.toFinset => f x.val)
  let E := (F.symm.trans D.symm).trans e
  have hle (x : X) : W x ≤ filteredSemiInvariant J iota lam d := by
    rw [filteredSemiInvariant_decomposition π iota hπ hex lam d J]
    exact le_iSup W x
  suffices h : ⇑(combineWeights V hs) = ⇑E by
    rw [h]
    exact E.bijective
  funext v
  let a := F.symm v
  let w := fun x : ↥hs.toFinset => Submodule.inclusion (hle x.val) (a x)
  have hsum : D.symm a = ∑ x, w x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact combineWeights_apply W hs a
  change combineWeights V hs v = e (D.symm a)
  rw [hsum, map_sum, combineWeights_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [← hcompat x.val (a x) (w x) rfl]
  exact congrArg Subtype.val ((f x.val).apply_symm_apply (v x)).symm

end Transport

variable (V : X → Submodule K M) {s : Set X} (hs : s.Finite)
  (h : Function.Bijective (combineWeights V hs)) {ι : ↥hs.toFinset → Type*}
  (b : ∀ x : ↥hs.toFinset, Module.Basis (ι x) K (V x.val))

/-- Index an assembled basis first by a weight in the support, then by a
basis vector in that weight space. -/
def combinedWeightBasis : Module.Basis (Σ x, ι x) K M :=
  (Pi.basis b).map (LinearEquiv.ofBijective (combineWeights V hs) h)

theorem combinedWeightBasis_apply (x : ↥hs.toFinset) (i : ι x) :
    combinedWeightBasis V hs h b ⟨x, i⟩ = (b x i).val := by
  classical
  rw [combinedWeightBasis, Module.Basis.map_apply, Pi.basis_apply]
  change combineWeights V hs (Pi.single x (b x i)) = _
  rw [combineWeights, LinearMap.lsum_piSingle]
  rfl

end Cutting.Hypertoric

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Pi

/-!
# Assembling the weight spaces in Theorem 6.1

Only finitely many weights occur. Projecting a sum onto a single weight
recovers its summand, so the finite sum is direct.
-/

@[expose] public section

noncomputable section

namespace Cutting.Hypertoric

variable {X K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (V : X → Submodule K M) (f : X → M →ₗ[K] M)
    (hfix : ∀ x, ∀ v ∈ V x, f x v = v)
    (hkill : ∀ x y, x ≠ y → ∀ v ∈ V y, f x v = 0)
    {s : Set X} (hs : s.Finite) (hout : ∀ x, x ∉ s → V x = ⊥)

/-- Add the components indexed by the finite support. -/
def combineWeights : ((x : ↥hs.toFinset) → ↥(V x.val)) →ₗ[K] M := by
  classical
  exact LinearMap.lsum K (fun x : ↥hs.toFinset => ↥(V x.val)) K
    (fun x => (V x.val).subtype)

theorem combineWeights_apply (v : (x : ↥hs.toFinset) → ↥(V x.val)) :
    combineWeights V hs v = ∑ x, (v x : M) := by
  simp [combineWeights, LinearMap.sum_apply]

include hout in
theorem combineWeights_range : LinearMap.range (combineWeights V hs) = ⨆ x, V x := by
  classical
  refine le_antisymm ?_ (iSup_le fun x => ?_)
  · intro w hw
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
    rw [combineWeights_apply]
    exact Submodule.sum_mem _ fun x _ => (le_iSup V x.val) (v x).property
  · by_cases hx : x ∈ s
    · intro v hv
      let i : ↥hs.toFinset := ⟨x, hs.mem_toFinset.mpr hx⟩
      refine LinearMap.mem_range.mpr ⟨Pi.single i (⟨v, hv⟩ : V i.val), ?_⟩
      rw [combineWeights, LinearMap.lsum_piSingle]
      rfl
    · rw [hout x hx]
      exact bot_le

include hfix hkill in
theorem project_combineWeights (v : (x : ↥hs.toFinset) → ↥(V x.val)) (x : ↥hs.toFinset) :
    f x.val (combineWeights V hs v) = (v x : M) := by
  rw [combineWeights_apply, map_sum, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · exact hfix _ _ (v x).property
  · intro y _ hy
    exact hkill _ _ (fun h => hy (Subtype.ext h.symm)) _ (v y).property

/-- On a finite support the product of the weight spaces is their direct sum. -/
def weightSumEquiv : ↥(⨆ x, V x) ≃ₗ[K] ((x : ↥hs.toFinset) → ↥(V x.val)) := by
  have hinj : Function.Injective (combineWeights V hs) := by
    intro u v h
    funext x
    apply Subtype.ext
    rw [← project_combineWeights V f hfix hkill hs u x, h,
      project_combineWeights V f hfix hkill hs v x]
  exact ((LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (combineWeights_range V hs hout))).symm

include hfix hkill hout in
theorem weightSumEquiv_apply (v : ↥(⨆ x, V x)) (x : ↥hs.toFinset) :
    (weightSumEquiv V f hfix hkill hs hout v x : M) = f x.val v := by
  obtain ⟨w, rfl⟩ := (weightSumEquiv V f hfix hkill hs hout).symm.surjective v
  rw [LinearEquiv.apply_symm_apply]
  exact (project_combineWeights V f hfix hkill hs w x).symm

variable [∀ x, FiniteDimensional K (V x)]

include hfix hkill hs hout in
theorem finiteDimensional_weightSum : FiniteDimensional K ↥(⨆ x, V x) :=
  (weightSumEquiv V f hfix hkill hs hout).symm.finiteDimensional

include hfix hkill hout in
theorem finrank_weightSum :
    Module.finrank K ↥(⨆ x, V x) = ∑ x ∈ hs.toFinset, Module.finrank K (V x) := by
  rw [(weightSumEquiv V f hfix hkill hs hout).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_attach hs.toFinset (fun x => Module.finrank K (V x))

end Cutting.Hypertoric

module

public import Cutting.Degeneration.NormalStalks
public import Mathlib.AlgebraicGeometry.Properties

/-!
# A dense open in the projective spectrum of a domain

A nonzero element of positive degree ensures that the zero ideal is a
point of Proj. Its closure is the whole scheme, so the basic open at
any such element is dense, and the scheme is integral.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration
open AlgebraicGeometry

variable {A σ : Type} [CommRing A] [IsDomain A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {m : ℕ}

theorem proj_dense_point (hf : f ∈ 𝒜 m) (hm : 0 < m) (hn : f ≠ 0) :
    ∃ x : Proj 𝒜, x ∈ Proj.basicOpen 𝒜 f ∧ closure ({x} : Set (Proj 𝒜)) = Set.univ := by
  have hn' : f ∉ (⊥ : HomogeneousIdeal 𝒜) := by
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot]
    exact hn
  let x : ProjectiveSpectrum 𝒜 :=
    ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance,
      fun h => hn' (h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hm hf))⟩
  refine ⟨x, hn', Set.eq_univ_of_forall fun y => ?_⟩
  exact (ProjectiveSpectrum.le_iff_mem_closure 𝒜 x y).mp
    (show (⊥ : HomogeneousIdeal 𝒜) ≤ _ from bot_le)

theorem proj_dense_basicOpen (hf : f ∈ 𝒜 m) (hm : 0 < m) (hn : f ≠ 0) :
    Dense (Proj.basicOpen 𝒜 f : Set (Proj 𝒜)) := by
  obtain ⟨x, hx, hcl⟩ := proj_dense_point 𝒜 hf hm hn
  intro y
  exact closure_mono (Set.singleton_subset_iff.mpr hx) (by rw [hcl]; trivial : y ∈ closure {x})

theorem proj_integral (hf : f ∈ 𝒜 m) (hm : 0 < m) (hn : f ≠ 0) :
    AlgebraicGeometry.IsIntegral (Proj 𝒜) := by
  obtain ⟨x, _, hcl⟩ := proj_dense_point 𝒜 hf hm hn
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  constructor
  · apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set (Proj 𝒜))
    rw [← hcl]
    exact isIrreducible_singleton.closure
  · have (y : Proj 𝒜) : _root_.IsReduced ((Proj 𝒜).presheaf.stalk y) := by
      have := projStalk_isDomain 𝒜 y
      infer_instance
    exact isReduced_of_isReduced_stalk _

end Cutting.Degeneration

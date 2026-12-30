module

public import Cutting.Degeneration.ConePoint
public import Cutting.Degeneration.ConeEvaluation

/-!
# Every closed projective point comes from an affine cone point

Avoid one positive homogeneous element outside the given homogeneous
prime. The resulting evaluation lies over a specialisation of the
original projective point, hence over that point itself.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

variable [IsAlgClosed K] [Algebra.FiniteType K R]
variable (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]

theorem conePoint_onto (p : ClosedProj 𝒜) :
    ∃ f : R →ₐ[K] K, ∃ hf : ConeNonzero 𝒜 f, conePoint 𝒜 f hf = p := by
  obtain ⟨m,hm,a,ha,hn⟩ := proj_homogeneous_nonzero 𝒜 p.val
  obtain ⟨f,hf,hne⟩ := eval_away_from_prime K p.val.asHomogeneousIdeal.toIdeal a hn
  have h : ConeNonzero 𝒜 f := ⟨m, hm, a, ha, hne⟩
  have hl : p.val ≤ conePrime 𝒜 f h := by
    change p.val.asHomogeneousIdeal ≤ (RingHom.ker f.toRingHom).homogeneousCore 𝒜
    rw [← HomogeneousIdeal.toIdeal_homogeneousCore_eq_self p.val.asHomogeneousIdeal]
    exact Ideal.homogeneousCore_mono 𝒜 hf
  have he := (ProjectiveSpectrum.le_iff_mem_closure 𝒜 _ _).mp hl
  rw [p.property.closure_eq, Set.mem_singleton_iff] at he
  exact ⟨f,h,Subtype.ext he⟩

end Cutting.Degeneration

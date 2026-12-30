module

public import Cutting.Degeneration.CutCompact
public import Cutting.Degeneration.AnalyticProjHausdorff

/-!
# From a compact moment level to the complex points of Proj

If homogeneous evaluation separates the compact orbits and reaches
every closed homogeneous prime, it descends to a homeomorphism. The
inverse is continuous by compactness and Hausdorff separation, so no
continuous choice of a balanced representative is required.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ R : Type} [Fintype ι] [Fintype κ] [CommRing R] [Algebra ℂ R]
  {L : Axis κ →L[ℂ] (ι → ℂ)} {E : Set (ι → ℝ)} {d t : ℝ}
  (K : Subgroup (ι → Circle)) (hc : IsCompact (cutLocus L E d t))
  (𝒜 : ℕ → Submodule ℂ R) [GradedAlgebra 𝒜] [Algebra.FiniteType ℂ R]
  (f : cutLocus L E d t → R →ₐ[ℂ] ℂ)
  (hf : ∀ x, ConeNonzero 𝒜 (f x))
  (hcont : ∀ m, ∀ a ∈ 𝒜 m, Continuous fun x => f x a)
  (honto : ∀ p : ClosedProj 𝒜, ∃ x, conePoint 𝒜 (f x) (hf x) = p)
  (heq : ∀ x y, conePoint 𝒜 (f x) (hf x) = conePoint 𝒜 (f y) (hf y) ↔
    cutMk K x = cutMk K y)

include hc hcont honto heq in
def cutProjHomeo : CutOrbit L E d t K ≃ₜ AnalyticProj 𝒜 := by
  let u : CutOrbit L E d t K → AnalyticProj 𝒜 :=
    Quotient.lift (fun x => ⟨conePoint 𝒜 (f x) (hf x)⟩)
      (fun x y h => congrArg AnalyticProj.mk ((heq x y).mpr (Quotient.sound h)))
  have hu : Continuous u :=
    (cutMk_isQuotientMap K).continuous_iff.mpr (continuous_analyticConePoint 𝒜 f hf hcont)
  have hb : Function.Bijective u := by
    constructor
    · intro a b
      obtain ⟨x,rfl⟩ := cutMk_surjective K a
      obtain ⟨y,rfl⟩ := cutMk_surjective K b
      exact fun h => (heq x y).mp (congrArg AnalyticProj.point h)
    · rintro ⟨p⟩
      obtain ⟨x,rfl⟩ := honto p
      exact ⟨cutMk K x,rfl⟩
  have : CompactSpace (cutLocus L E d t) := isCompact_iff_compactSpace.mp hc
  exact (Equiv.ofBijective u hb).toHomeomorphOfContinuousClosed hu hu.isClosedMap

@[simp]
theorem cutProjHomeo_mk (x : cutLocus L E d t) :
    (cutProjHomeo K hc 𝒜 f hf hcont honto heq (cutMk K x)).point =
      conePoint 𝒜 (f x) (hf x) := rfl

end Cutting.Degeneration.Transport

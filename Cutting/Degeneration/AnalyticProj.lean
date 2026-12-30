module

public import Cutting.Degeneration.ConePointScale
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The complex topology on the closed points of Proj

The standard open where b is nonzero has regular coordinates a/b
for homogeneous sections of the same degree (including powers of b
as denominators). We give the complex points the topology generated
by inverse images of ordinary open sets in ℂ under these coordinates.
The separate type keeps this topology distinct from the Zariski one.
-/

@[expose] public noncomputable section

open TopologicalSpace
namespace Cutting.Degeneration

variable {R : Type} [CommRing R] [Algebra ℂ R]
  (𝒜 : ℕ → Submodule ℂ R) [GradedAlgebra 𝒜]

structure AnalyticProj where
  point : ClosedProj 𝒜

def analyticProjEquiv : AnalyticProj 𝒜 ≃ ClosedProj 𝒜 where
  toFun p := p.point
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The part of the chart D₊(b) on which a/b belongs to U. -/
def projRatioSet (a b : R) (U : Set ℂ) : Set (AnalyticProj 𝒜) :=
  {p | ∃ f : R →ₐ[ℂ] ℂ, ∃ hf : ConeNonzero 𝒜 f,
    conePoint 𝒜 f hf = p.point ∧ f b ≠ 0 ∧ f a / f b ∈ U}

theorem mem_projRatioSet {m : ℕ} {a b : R} (ha : a ∈ 𝒜 m) (hb : b ∈ 𝒜 m)
    (U : Set ℂ) (f : R →ₐ[ℂ] ℂ) (hf : ConeNonzero 𝒜 f) :
    (⟨conePoint 𝒜 f hf⟩ : AnalyticProj 𝒜) ∈ projRatioSet 𝒜 a b U ↔
      f b ≠ 0 ∧ f a / f b ∈ U := by
  refine ⟨?_, fun h => ⟨f,hf,rfl,h⟩⟩
  rintro ⟨g,hg,he,hne,hU⟩
  change conePoint 𝒜 g hg = conePoint 𝒜 f hf at he
  obtain ⟨c,hc,h⟩ := conePoint_scale he
  rw [h m a ha,h m b hb,mul_div_mul_left _ _ (pow_ne_zero m hc)] at hU
  exact ⟨(conePoint_eq_iff.mp he m b hb).not.mp hne,hU⟩

instance : TopologicalSpace (AnalyticProj 𝒜) :=
  generateFrom {s | ∃ m : ℕ, ∃ a ∈ 𝒜 m, ∃ b ∈ 𝒜 m, ∃ U : Set ℂ, IsOpen U ∧
    s = projRatioSet 𝒜 a b U}

theorem isOpen_projRatioSet {m : ℕ} {a b : R} (ha : a ∈ 𝒜 m) (hb : b ∈ 𝒜 m)
    {U : Set ℂ} (hU : IsOpen U) : IsOpen (projRatioSet 𝒜 a b U) :=
  isOpen_generateFrom_of_mem ⟨m,a,ha,b,hb,U,hU,rfl⟩

/-- Continuity in homogeneous coordinates suffices, even for a grading
that is not generated in degree one. -/
theorem continuous_analyticConePoint {X : Type} [TopologicalSpace X]
    (f : X → R →ₐ[ℂ] ℂ) (hf : ∀ x, ConeNonzero 𝒜 (f x))
    (hc : ∀ m, ∀ a ∈ 𝒜 m, Continuous fun x => f x a) :
    Continuous fun x => (⟨conePoint 𝒜 (f x) (hf x)⟩ : AnalyticProj 𝒜) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨m,a,ha,b,hb,U,hU,rfl⟩
  simp only [Set.preimage, mem_projRatioSet 𝒜 ha hb]
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hn,hu⟩
  exact Filter.inter_mem ((hc m b hb).continuousAt.eventually_ne hn)
    (((hc m a ha).continuousAt.div (hc m b hb).continuousAt hn).preimage_mem_nhds
      (hU.mem_nhds hu))

end Cutting.Degeneration

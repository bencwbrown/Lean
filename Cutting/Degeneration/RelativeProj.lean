module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Proj over an affine base

The base map is the composite through the spectrum of degree zero.
The affine open cover in mathlib is indexed by all positive homogeneous
elements. Its coordinate rings embed in the ordinary localisations. Over a
principal ideal domain this gives flatness on each member of that cover.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
namespace Cutting.Degeneration

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The structure morphism over the coefficient ring. -/
def projToBase : Proj 𝒜 ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))

def chartScalars (f : A) : R →+* Away 𝒜 f :=
  (fromZeroRingHom 𝒜 (Submonoid.powers f)).comp (algebraMap R (𝒜 0))

@[reassoc]
theorem awayι_projToBase {m : ℕ} (f : A) (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    Proj.awayι 𝒜 f hf hm ≫ projToBase 𝒜 = Spec.map (CommRingCat.ofHom (chartScalars 𝒜 f)) := by
  rw [projToBase, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

theorem val_chartScalars (f : A) (r : R) :
    (chartScalars 𝒜 f r).val = algebraMap R (Localization.Away f) r := by
  change Localization.mk (algebraMap R A r) (1 : Submonoid.powers f) = _
  rfl

theorem chartScalars_flat [IsDomain R] [IsBezout R] [Module.Flat R A] (f : A) :
    (chartScalars 𝒜 f).Flat := by
  let _ := (chartScalars 𝒜 f).toAlgebra
  let _ : Module.Flat R (Localization.Away f) := Localization.flat A (Submonoid.powers f)
  have ht : Module.IsTorsionFree R (Away 𝒜 f) := by
    refine Function.Injective.moduleIsTorsionFree (fun x : Away 𝒜 f => x.val)
      (val_injective _) ?_
    intro r x
    rw [Algebra.smul_def, val_mul, RingHom.algebraMap_toAlgebra, val_chartScalars,
      Algebra.smul_def]
  change Module.Flat R (Away 𝒜 f)
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  exact ht

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Flatness of the scheme morphism, checked on the actual standard opens. -/
theorem projToBase_flat [IsDomain R] [IsBezout R] [Module.Flat R A] :
    Flat (projToBase 𝒜) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) (Proj.affineOpenCover 𝒜).openCover]
  intro i
  change Flat (Proj.awayι 𝒜 i.2.val i.2.property i.1.property ≫ projToBase 𝒜)
  rw [awayι_projToBase, Flat.SpecMap_iff]
  exact chartScalars_flat 𝒜 i.2.val

/-- Over the given base we need the degree-zero comparison to be an isomorphism. -/
theorem projToBase_proper [Algebra.FiniteType R A]
    (h₀ : Function.Bijective (algebraMap R (𝒜 0))) :
    IsProper (projToBase 𝒜) := by
  let _ : IsScalarTower R (𝒜 0) A := by
    constructor
    intro r x y
    change (r • x.val) * y = r • (x.val * y)
    exact smul_mul_assoc r _ _
  let _ := Algebra.FiniteType.of_restrictScalars_finiteType R (𝒜 0) A
  let _ : IsIso (CommRingCat.ofHom (algebraMap R (𝒜 0))) :=
    (RingEquiv.ofBijective _ h₀).toCommRingCatIso.isIso_hom
  unfold projToBase
  infer_instance

end Cutting.Degeneration

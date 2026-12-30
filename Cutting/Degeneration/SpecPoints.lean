module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# Scheme-valued points of affine schemes

A map from an arbitrary scheme W to Spec R is determined by the images
in Γ(W, ⊤) of the elements of R. We record the two naturality identities
and the factorisation through the canonical map from W to its affinisation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration

variable {W V : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]

/-- Evaluate functions at a point with values in W. -/
def specEval (a : W ⟶ Spec (CommRingCat.of R)) : R →+* Γ(W, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ a.appTop).hom

@[reassoc]
theorem specEval_fac (a : W ⟶ Spec (CommRingCat.of R)) :
    W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (specEval a)) = a := by
  change W.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ a.appTop) = a
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem specEval_injective : Function.Injective (@specEval W R _) := by
  intro a b h
  calc
    a = _ := (specEval_fac a).symm
    _ = b := by rw [h, specEval_fac]

theorem specEval_comp (a : W ⟶ Spec (CommRingCat.of R)) (f : S →+* R) :
    specEval (a ≫ Spec.map (CommRingCat.ofHom f)) = (specEval a).comp f := by
  unfold specEval
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem specEval_precomp (u : V ⟶ W) (a : W ⟶ Spec (CommRingCat.of R)) :
    specEval (u ≫ a) = u.appTop.hom.comp (specEval a) := rfl

theorem specEval_toSpecΓ (W : Scheme.{0}) : specEval W.toSpecΓ = RingHom.id _ := by
  change ((Scheme.ΓSpecIso Γ(W, ⊤)).inv ≫ W.toSpecΓ.appTop).hom = RingHom.id _
  rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
  rfl

end Cutting.Degeneration

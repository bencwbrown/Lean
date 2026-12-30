module

public import Cutting.Degeneration.ProjRatios
public import Cutting.Degeneration.ScaledIso

/-!
# Pulling coordinate ratios back through the Veronese isomorphism

The gluing of scaled charts identifies each standard open with its
counterpart. On sections the pullback sends a/b to F(a)/F(b), so the
transition functions for degree one become those for degree N.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace Cutting.Degeneration.Scaled

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {N : ℕ} (F : Scaled 𝒜 ℬ N) (hi : Function.Injective F.hom) {m : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- A single chart in the gluing has the entire corresponding open as
its preimage, since the comparison of projective spectra is invertible. -/
theorem projIso_preimage_basicOpen (a : 𝒜 m) (hm : 0 < m) :
    (F.projIso hi).hom ⁻¹ᵁ Proj.basicOpen 𝒜 a.val = Proj.basicOpen ℬ (F.hom a.val) := by
  let i : Index 𝒜 := ⟨⟨m, hm⟩, a⟩
  have e : (F.projIso hi).hom ''ᵁ (F.imageCharts.ι i).opensRange =
      ((allCharts 𝒜).ι i).opensRange := by
    rw [← Scheme.Hom.opensRange_comp, ← Scheme.Hom.opensRange_comp_of_isIso
      (F.chartIso hi i).hom ((allCharts 𝒜).ι i)]
    apply TopologicalSpace.Opens.ext
    rw [Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange, F.projIso_chart]
  change (F.projIso hi).hom ''ᵁ
    (Proj.awayι ℬ (F.hom a.val) (F.mem a.property) (Nat.mul_pos hm F.pos)).opensRange =
    (Proj.awayι 𝒜 a.val a.property hm).opensRange at e
  rw [Proj.opensRange_awayι, Proj.opensRange_awayι] at e
  rw [← e, Scheme.Hom.preimage_image_eq]

/-- On chart rings, the pullback of sections is precisely the scaled
map of degree-zero localisations. -/
theorem projIso_awayToSection (b : 𝒜 m) (hm : 0 < m) :
    Proj.awayToSection 𝒜 b.val ≫ (F.projIso hi).hom.appLE
      (Proj.basicOpen 𝒜 b.val) (Proj.basicOpen ℬ (F.hom b.val))
        (F.projIso_preimage_basicOpen hi b hm).ge =
    CommRingCat.ofHom (F.away b.val) ≫ Proj.awayToSection ℬ (F.hom b.val) := by
  have h : Proj.awayι ℬ (F.hom b.val) (F.mem b.property) (Nat.mul_pos hm F.pos) ≫
      (F.projIso hi).hom = Spec.map (CommRingCat.ofHom (F.away b.val)) ≫
        Proj.awayι 𝒜 b.val b.property hm :=
    F.projIso_chart hi ⟨⟨m, hm⟩, b⟩
  rw [Proj.awayι, Proj.awayι, Category.assoc,
    ← Scheme.Hom.resLE_comp_ι _ (F.projIso_preimage_basicOpen hi b hm).ge,
    ← Category.assoc, ← Category.assoc, cancel_mono, Iso.inv_comp_eq, ← Category.assoc,
    Iso.eq_comp_inv] at h
  let hU := Proj.isAffineOpen_basicOpen ℬ _ (F.mem b.property) (Nat.mul_pos hm F.pos)
  apply Spec.map_injective
  rw [← cancel_epi hU.isoSpec.hom, IsAffineOpen.isoSpec_hom, Spec.map_comp, Spec.map_comp,
    Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, ← Category.assoc]
  exact h

/-- The degree-one homogeneous coordinate viewed in the original degree N. -/
def imageOne (a : 𝒜 1) : ℬ N :=
  ⟨F.hom a.val, by simpa only [one_mul] using F.mem a.property⟩

theorem projIso_ratio (a b : 𝒜 1) :
    (F.projIso hi).hom.appLE (Proj.basicOpen 𝒜 b.val) (Proj.basicOpen ℬ (F.hom b.val))
      (F.projIso_preimage_basicOpen hi b Nat.one_pos).ge (Twist.ratio a b le_rfl) =
    Twist.ratio (F.imageOne a) (F.imageOne b) le_rfl := by
  let x : Away 𝒜 b.val := HomogeneousLocalization.mk ⟨1, a, b, ⟨1, pow_one _⟩⟩
  let y : Away ℬ (F.hom b.val) :=
    HomogeneousLocalization.mk ⟨N, F.imageOne a, F.imageOne b, ⟨1, pow_one _⟩⟩
  have hxy : F.away b.val x = y := by
    rw [ext_iff_val, F.away_val]
    dsimp only [x, y]
    rw [val_mk, val_mk, Localization.mk_eq_mk', IsLocalization.map_mk',
      ← Localization.mk_eq_mk']
    rfl
  have h := congrArg (fun g => g.hom x) (F.projIso_awayToSection hi b Nat.one_pos)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom,
    hxy] at h
  exact h

end Cutting.Degeneration.Scaled

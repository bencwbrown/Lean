module

public import Cutting.Degeneration.Scaled

/-!
# Gluing on a multiplicatively closed family of standard opens

In the Veronese comparison the image of the irrelevant ideal need only
contain a power of each positive homogeneous element. We work with the
resulting open cover, indexed on both sides by the same set. On overlaps
the two restrictions are the usual maps to the chart at the product.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
namespace Cutting.Degeneration

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

structure ProjCharts (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (I : Type) (mul : I → I → I) where
  elem : I → A
  deg : I → ℕ
  mem : ∀ i, elem i ∈ 𝒜 (deg i)
  pos : ∀ i, 0 < deg i
  prod : ∀ i j, elem (mul i j) = elem i * elem j
  covers : ∀ x : Proj 𝒜, ∃ i, x ∈ Proj.basicOpen 𝒜 (elem i)

namespace ProjCharts

variable {I : Type} {mul : I → I → I} (C : ProjCharts 𝒜 I mul)

def cover : (Proj 𝒜).AffineOpenCover where
  I₀ := I
  X i := CommRingCat.of (Away 𝒜 (C.elem i))
  f i := Proj.awayι 𝒜 (C.elem i) (C.mem i) (C.pos i)
  idx x := (C.covers x).choose
  covers x := by
    change x ∈ (Proj.awayι 𝒜 _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (C.covers x).choose_spec

abbrev chart (i : I) := Spec (CommRingCat.of (Away 𝒜 (C.elem i)))

abbrev ι (i : I) := Proj.awayι 𝒜 (C.elem i) (C.mem i) (C.pos i)

def left (i j : I) : C.chart (mul i j) ⟶ C.chart i :=
  Spec.map (CommRingCat.ofHom (awayMap 𝒜 (C.mem j) (C.prod i j)))

def right (i j : I) : C.chart (mul i j) ⟶ C.chart j :=
  Spec.map (CommRingCat.ofHom (awayMap 𝒜 (C.mem i) ((C.prod i j).trans (mul_comm _ _))))

theorem overlap (i j : I) : C.left i j ≫ C.ι i = C.right i j ≫ C.ι j := by
  let e := Proj.pullbackAwayιIso 𝒜 (C.mem i) (C.pos i) (C.mem j) (C.pos j) (C.prod i j)
  have h₁ : e.inv ≫ pullback.fst (C.ι i) (C.ι j) = C.left i j :=
    Proj.pullbackAwayιIso_inv_fst ..
  have h₂ : e.inv ≫ pullback.snd (C.ι i) (C.ι j) = C.right i j :=
    Proj.pullbackAwayιIso_inv_snd ..
  rw [← h₁, ← h₂, Category.assoc, Category.assoc, pullback.condition]

variable {X : Scheme.{0}} (g : ∀ i, C.chart i ⟶ X)
  (hg : ∀ i j, C.left i j ≫ g i = C.right i j ≫ g j)

include hg in
theorem compatible (i j : I) :
    pullback.fst (C.ι i) (C.ι j) ≫ g i = pullback.snd (C.ι i) (C.ι j) ≫ g j := by
  let e := Proj.pullbackAwayιIso 𝒜 (C.mem i) (C.pos i) (C.mem j) (C.pos j) (C.prod i j)
  rw [← cancel_epi e.inv, ← Category.assoc, ← Category.assoc]
  have h₁ : e.inv ≫ pullback.fst (C.ι i) (C.ι j) = C.left i j :=
    Proj.pullbackAwayιIso_inv_fst ..
  have h₂ : e.inv ≫ pullback.snd (C.ι i) (C.ι j) = C.right i j :=
    Proj.pullbackAwayιIso_inv_snd ..
  rw [h₁, h₂, hg]

def glue (hg : ∀ i j, C.left i j ≫ g i = C.right i j ≫ g j) : Proj 𝒜 ⟶ X :=
  C.cover.openCover.glueMorphisms g (C.compatible g hg)

@[reassoc]
theorem ι_glue (i : I) : C.ι i ≫ C.glue g hg = g i :=
  C.cover.openCover.ι_glueMorphisms g (C.compatible g hg) i

theorem hom_ext {u v : Proj 𝒜 ⟶ X} (h : ∀ i, C.ι i ≫ u = C.ι i ≫ v) : u = v :=
  C.cover.openCover.hom_ext _ _ h

/-- Isomorphisms on corresponding charts glue to an isomorphism.
The compatibility equations on the overlap also control the inverse maps. -/
def glueIso (D : ProjCharts ℬ I mul) (e : ∀ i, C.chart i ≅ D.chart i)
    (hl : ∀ i j, C.left i j ≫ (e i).hom = (e (mul i j)).hom ≫ D.left i j)
    (hr : ∀ i j, C.right i j ≫ (e j).hom = (e (mul i j)).hom ≫ D.right i j) :
    {u : Proj 𝒜 ≅ Proj ℬ // ∀ i, C.ι i ≫ u.hom = (e i).hom ≫ D.ι i} := by
  let f := fun i => (e i).hom ≫ D.ι i
  let k := fun i => (e i).inv ≫ C.ι i
  have hf (i j) : C.left i j ≫ f i = C.right i j ≫ f j := by
    unfold f
    rw [← Category.assoc, ← Category.assoc, hl, hr, Category.assoc, Category.assoc, D.overlap]
  have hk (i j) : D.left i j ≫ k i = D.right i j ≫ k j := by
    unfold k
    rw [← cancel_epi (e (mul i j)).hom, ← Category.assoc _ (D.left i j),
      ← Category.assoc _ (D.right i j), ← hl, ← hr, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, C.overlap]
  refine ⟨⟨C.glue f hf, D.glue k hk, ?_, ?_⟩, fun i => C.ι_glue f hf i⟩
  · apply C.hom_ext
    intro i
    rw [ι_glue_assoc, Category.comp_id]
    unfold f
    rw [Category.assoc, ι_glue]
    exact (e i).hom_inv_id_assoc _
  · apply D.hom_ext
    intro i
    rw [ι_glue_assoc, Category.comp_id]
    unfold k
    rw [Category.assoc, ι_glue]
    exact (e i).inv_hom_id_assoc _

end ProjCharts
end Cutting.Degeneration

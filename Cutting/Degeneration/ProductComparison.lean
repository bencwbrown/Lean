module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Comparing two presentations of a restricted family

The first square presents the restriction, the second presents the scalar
extension of a model of the fixed fibre. The third square identifies this
model with the actual scheme fibre. An isomorphism between the two upper
left corners over the new base gives a product with that scheme fibre.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {X Y U V T A B : Scheme.{0}} {π : X ⟶ A} {r : T ⟶ A}
  {s : T ⟶ B} {o : B ⟶ A} {p : Y ⟶ B}

def productComparison {a : U ⟶ X} {b : U ⟶ T} {c : V ⟶ Y} {d : V ⟶ T} {m : Y ⟶ X}
    (family : IsPullback a b π r) (constant : IsPullback c d p s)
    (fibre : IsPullback m p π o) (i : U ≅ V) (hi : i.hom ≫ d = b) :
    {e : pullback π r ≅ pullback (pullback.snd π o) s //
      e.hom ≫ pullback.snd (pullback.snd π o) s = pullback.snd π r} := by
  have h : IsPullback (c ≫ fibre.isoPullback.hom) d (pullback.snd π o) s :=
    constant.of_iso (.refl _) fibre.isoPullback (.refl _) (.refl _)
      (by simp) (by simp) (by simp) (by simp)
  refine ⟨family.isoPullback.symm ≪≫ i ≪≫ h.isoPullback, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    h.isoPullback_hom_snd, hi, family.isoPullback_inv_snd]

/-- Pull back a product presentation along an arbitrary map to the new base. -/
def productFurtherBaseChange {Y : Scheme.{0}} {q : Y ⟶ B}
    (e : pullback π r ≅ pullback q s)
    (he : e.hom ≫ pullback.snd q s = pullback.snd π r)
    {W : Scheme.{0}} (u : W ⟶ T) :
    {j : pullback π (u ≫ r) ≅ pullback q (u ≫ s) //
      j.hom ≫ pullback.snd q (u ≫ s) = pullback.snd π (u ≫ r)} := by
  have h := IsPullback.of_hasPullback (pullback.snd π r) u
  have h' : IsPullback (pullback.fst (pullback.snd π r) u ≫ e.hom)
      (pullback.snd (pullback.snd π r) u) (pullback.snd q s) u :=
    h.of_iso (.refl _) e (.refl _) (.refl _) (by simp) (by simp) (by simp [he]) (by simp)
  have f := h.paste_horiz (IsPullback.of_hasPullback π r)
  have g := h'.paste_horiz (IsPullback.of_hasPullback q s)
  refine ⟨f.isoPullback.symm ≪≫ g.isoPullback, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, g.isoPullback_hom_snd,
    f.isoPullback_inv_snd]

end Cutting.Degeneration

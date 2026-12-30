module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Two criteria for identifying a fibre

On rings, a surjective change of base gives a pushout as soon as the
second quotient has the predicted kernel. For schemes, a chart with
exactly the inverse image of an open as its range computes the restriction
of the map to that open.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

set_option backward.isDefEq.respectTransparency false in
theorem quotient_pushout {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    (i : R →+* A) (e : R →+* S) (g : A →+* B) (j : S →+* B)
    (h : ∀ r, g (i r) = j (e r)) (hs : Function.Surjective e) (hg : Function.Surjective g)
    (p : R) (hp : e p = 0) (hk : ∀ x, g x = 0 → ∃ y, x = i p * y) :
    IsPushout (CommRingCat.ofHom i) (CommRingCat.ofHom e)
      (CommRingCat.ofHom g) (CommRingCat.ofHom j) := by
  apply IsPushout.of_isColimit' ⟨by ext r; exact h r⟩
  apply PushoutCocone.isColimitAux'
  intro s
  have he (r : R) : s.inl.hom (i r) = s.inr.hom (e r) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) r
  have hn : RingHom.ker g ≤ RingHom.ker s.inl.hom := by
    intro x hx
    obtain ⟨y, rfl⟩ := hk x (RingHom.mem_ker.mp hx)
    rw [RingHom.mem_ker, map_mul, he, hp, map_zero, zero_mul]
  let u := g.liftOfSurjective hg ⟨s.inl.hom, hn⟩
  have hu (a : A) : u (g a) = s.inl.hom a :=
    g.liftOfSurjective_comp_apply hg ⟨s.inl.hom, hn⟩ a
  refine ⟨CommRingCat.ofHom u, ?_, ?_, ?_⟩
  · ext a
    exact hu a
  · ext b
    obtain ⟨r, rfl⟩ := hs b
    change u (j (e r)) = s.inr.hom (e r)
    rw [← h, hu, he]
  · intro l hl _
    ext b
    obtain ⟨a, rfl⟩ := hg b
    change l.hom (g a) = u (g a)
    rw [hu]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) a

/-- Use a chosen presentation of the inverse image to check a pullback locally. -/
theorem pullback_on_chart {W X Y Z U V : Scheme.{0}} (g : W ⟶ X) (j : W ⟶ Y)
    (i : X ⟶ Z) (e : Y ⟶ Z) (u : U ⟶ X) (v : V ⟶ W)
    [IsOpenImmersion u] [IsOpenImmersion v] (g' : V ⟶ U)
    (h : v ≫ g = g' ≫ u) (hr : v.opensRange = g ⁻¹ᵁ u.opensRange)
    (hp : IsPullback g' (v ≫ j) (u ≫ i) e) :
    IsPullback (pullback.snd g u) (pullback.fst g u ≫ j) (u ≫ i) e := by
  have hr' : Set.range v = Set.range (pullback.fst g u) := by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
      Scheme.Hom.opensRange_pullbackFst, hr]
  let a := IsOpenImmersion.isoOfRangeEq v (pullback.fst g u) hr'
  have ha : a.hom ≫ pullback.fst g u = v := IsOpenImmersion.isoOfRangeEq_hom_fac ..
  refine hp.of_iso a (.refl _) (.refl _) (.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, ← cancel_mono u, Category.assoc,
      ← pullback.condition, ← Category.assoc, ha, h]
  · rw [Iso.refl_hom, Category.comp_id, ← Category.assoc, ha]

end Cutting.Degeneration

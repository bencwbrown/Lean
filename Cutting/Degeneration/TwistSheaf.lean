module

public import Cutting.Degeneration.TwistSections

/-!
# Gluing sections of the twist

On any open cover we first glue the coordinates in each frame, then
check their transition equations locally. The index sets need not be finite.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration.Twist

set_option backward.isDefEq.respectTransparency false

variable {R A I : Type} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {N : ℕ}
  (f : I → 𝒜 N) (m : ℕ) {U V W : (Proj 𝒜).Opens}

variable {f m} {J : Type} (O : J → (Proj 𝒜).Opens) (ho : ∀ j, O j ≤ U)
  (hcov : U ≤ ⨆ j, O j)

include hcov in
private theorem covered (h : V ≤ U) : V ≤ ⨆ j, V ⊓ O j := by
  rw [← inf_iSup_eq, inf_eq_left.mpr (h.trans hcov)]

include hcov in
private theorem eq_local (h : V ≤ U) (s t : Γ(Proj 𝒜, V))
    (he : ∀ j, res (inf_le_left (b := O j)) s = res inf_le_left t) : s = t :=
  (Proj 𝒜).sheaf.eq_of_locally_eq' (fun j => V ⊓ O j) V
    (fun _ => homOfLE inf_le_left) (covered O hcov h) s t he

include ho hcov in
theorem gluing (s : ∀ j, sections f m (O j))
    (hs : ∀ j k, restrict (V := O j ⊓ O k) inf_le_left (s j) = restrict inf_le_right (s k)) :
    ∃! t : sections f m U, ∀ j, restrict (ho j) t = s j := by
  have ex (i : I) (V : (Proj 𝒜).Opens) (h : V ≤ U) (hi : V ≤ chart f i) :
      ∃ a : Γ(Proj 𝒜, V), ∀ j, res (inf_le_left (b := O j)) a =
        onOpen (s j).val i (V ⊓ O j) inf_le_right (inf_le_left.trans hi) := by
    apply ExistsUnique.exists
    refine (Proj 𝒜).sheaf.existsUnique_gluing' (fun j => V ⊓ O j) _
      (fun _ => homOfLE inf_le_left) (covered O hcov h) _ ?_
    intro j k
    let T := V ⊓ O j ⊓ (V ⊓ O k)
    have hj : T ≤ O j := inf_le_left.trans inf_le_right
    have hk : T ≤ O k := inf_le_right.trans inf_le_right
    have ht : T ≤ chart f i := inf_le_left.trans (inf_le_left.trans hi)
    exact ((s j).property.1 i _ _ _ T inf_le_left).trans
      ((congrArg (fun z : sections f m (O j ⊓ O k) =>
        onOpen z.val i T (le_inf hj hk) ht) (hs j k)).trans
        ((s k).property.1 i _ _ _ T inf_le_right).symm)
  choose a ha using ex
  have spec (i V h hi j T) (k : T ≤ V) (l : T ≤ O j) :
      res k (a i V h hi) = onOpen (s j).val i T l (k.trans hi) :=
    (congrArg (res (le_inf k l)) (ha i V h hi j)).trans
      ((s j).property.1 _ _ _ _ _ _)
  have ok : (fun i (p : Patch f i U) => a i p.V p.le p.sub) ∈ sections f m U := by
    constructor
    · intro i V h hi W e
      apply eq_local O hcov (e.trans h)
      intro j
      exact (spec i V h hi j _ (inf_le_left.trans e) inf_le_right).trans
        (spec i W (e.trans h) (e.trans hi) j _ inf_le_left inf_le_right).symm
    · intro i k V h hi hk
      change a i V h hi * _ = a k V h hk
      apply eq_local O hcov h
      intro j
      rw [map_mul, map_pow, spec i V h hi j _ inf_le_left inf_le_right,
        spec k V h hk j _ inf_le_left inf_le_right]
      exact (s j).property.2 i k _ _ _ _
  refine ⟨⟨_, ok⟩, ?_, ?_⟩
  · intro j
    apply Subtype.ext
    funext i p
    exact spec i p.V (p.le.trans (ho j)) p.sub j _ le_rfl p.le
  · intro t ht
    apply Subtype.ext
    funext i p
    apply eq_local O hcov p.le (onOpen t.val i p.V p.le p.sub) (a i p.V p.le p.sub)
    intro j
    rw [ha]
    exact (t.property.1 i _ _ _ _ inf_le_left).trans
      (congrArg (fun z : sections f m (O j) =>
        onOpen z.val i (p.V ⊓ O j) inf_le_right (inf_le_left.trans p.sub)) (ht j))

end Cutting.Degeneration.Twist

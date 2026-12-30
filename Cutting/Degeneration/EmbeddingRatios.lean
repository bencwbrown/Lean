module

public import Cutting.Degeneration.ScaledRatios
public import Cutting.Degeneration.ProjectiveEmbedding

/-!
# Hyperplane coordinates on the actual projective embedding

Pulling a standard projective chart back first along the graded
quotient and then through the Veronese comparison gives the chart of
the corresponding degree-N form. The coordinate ratios and hence
the units on overlaps pull back to the ratios of these forms.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
namespace Cutting.Degeneration.Scaled

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {N : ℕ} (F : Scaled 𝒜 ℬ N) (hi : Function.Injective F.hom)
  {n : ℕ} (x : Fin (n+1) → A) (hx : ∀ i, x i ∈ 𝒜 1) (ht : Algebra.adjoin R (Set.range x) = ⊤)

set_option backward.isDefEq.respectTransparency false

/-- The coordinate Xᵢ in the polynomial ring defining projective space. -/
def coord (R : Type) [CommRing R] (i : Fin (n+1)) :
    homogeneousSubmodule (Fin (n+1)) R 1 :=
  ⟨X i, isHomogeneous_X R i⟩

abbrev coordOpen (R : Type) [CommRing R] (i : Fin (n+1)) : (projectiveSpace R n).Opens :=
  Proj.basicOpen (homogeneousSubmodule (Fin (n+1)) R) (coord R i).val

private theorem coord_image (i : Fin (n+1)) :
    (linearPresentation 𝒜 x hx ht).graded.gradedAddHom 1 (coord R i) = ⟨x i, hx i⟩ := by
  apply Subtype.ext
  exact aeval_X x i

theorem embedding_preimage_coord (i : Fin (n+1)) :
    F.embedding hi x hx ht ⁻¹ᵁ coordOpen R i = Proj.basicOpen ℬ (F.hom (x i)) := by
  rw [embedding, Scheme.Hom.comp_preimage]
  change (F.projIso hi).hom ⁻¹ᵁ Proj.basicOpen 𝒜
    ((linearPresentation 𝒜 x hx ht).graded.gradedAddHom 1 (coord R i)).val = _
  rw [coord_image]
  exact F.projIso_preimage_basicOpen hi ⟨x i, hx i⟩ Nat.one_pos

/-- The chart calculation for the quotient holds for arbitrary linear forms. -/
private theorem embedding_ratio_aux (a b : homogeneousSubmodule (Fin (n+1)) R 1)
    (u v : 𝒜 1)
    (hu : (linearPresentation 𝒜 x hx ht).graded.gradedAddHom 1 a = u)
    (hv : (linearPresentation 𝒜 x hx ht).graded.gradedAddHom 1 b = v)
    (he : Proj.basicOpen ℬ (F.hom v.val) ≤ F.embedding hi x hx ht ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule (Fin (n+1)) R) b.val) :
    (F.embedding hi x hx ht).appLE _ _ he (Twist.ratio a b le_rfl) =
      Twist.ratio (F.imageOne u) (F.imageOne v) le_rfl := by
  subst u v
  let G := linearPresentation 𝒜 x hx ht
  unfold embedding immersion at he ⊢
  rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply, Twist.ratio_pullback]
  exact F.projIso_ratio hi (G.graded.gradedAddHom 1 a) (G.graded.gradedAddHom 1 b)

/-- Xᵢ/Xⱼ restricts to the ratio of the chosen forms of degree N. -/
theorem embedding_ratio (i j : Fin (n+1)) :
    (F.embedding hi x hx ht).appLE (coordOpen R j) (Proj.basicOpen ℬ (F.hom (x j)))
      (F.embedding_preimage_coord hi x hx ht j).ge (Twist.ratio (coord R i) (coord R j) le_rfl) =
    Twist.ratio (F.imageOne ⟨x i, hx i⟩) (F.imageOne ⟨x j, hx j⟩) le_rfl :=
  F.embedding_ratio_aux hi x hx ht _ _ _ _ (coord_image x hx ht i) (coord_image x hx ht j) _

include hi hx ht in
/-- These particular degree-N coordinates cover the source of the embedding. -/
theorem embedding_coord_cover :
    ∀ y : Proj ℬ, ∃ i, y ∈ Proj.basicOpen ℬ (F.hom (x i)) := by
  have hgen : Algebra.adjoin (𝒜 0) (Set.range x) = ⊤ := by
    apply top_unique
    intro y hy'
    clear hy'
    have hy : y ∈ Algebra.adjoin R (Set.range x) := by rw [ht]; trivial
    induction hy using Algebra.adjoin_induction with
    | mem _ h => exact Algebra.subset_adjoin h
    | algebraMap r =>
      have hr : algebraMap R A r ∈ 𝒜 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (𝒜 0).smul_mem _ (SetLike.one_mem_graded 𝒜)
      exact Subalgebra.algebraMap_mem _ (⟨_, hr⟩ : 𝒜 0)
    | add _ _ _ _ h k => exact add_mem h k
    | mul _ _ _ _ h k => exact mul_mem h k
  have h := Proj.iSup_basicOpen_eq_top' 𝒜 x (fun i => ⟨1, hx i⟩) hgen
  intro y
  have hy := h.ge (Set.mem_univ ((F.projIso hi).hom y))
  obtain ⟨i, hi'⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  refine ⟨i, ?_⟩
  rw [← F.projIso_preimage_basicOpen hi ⟨x i, hx i⟩ Nat.one_pos]
  exact hi'

theorem embedding_preimage_overlap (i j : Fin (n+1)) :
    F.embedding hi x hx ht ⁻¹ᵁ (coordOpen R i ⊓ coordOpen R j) =
      Proj.basicOpen ℬ (F.hom (x i)) ⊓ Proj.basicOpen ℬ (F.hom (x j)) := by
  rw [Scheme.Hom.preimage_inf, embedding_preimage_coord, embedding_preimage_coord]

private theorem restrict_appLE {Y Z : Scheme.{0}} (g : Y ⟶ Z) {U U' : Z.Opens} {V V' : Y.Opens}
    (hu : U' ≤ U) (hv : V' ≤ V) (h : V ≤ g ⁻¹ᵁ U) (h' : V' ≤ g ⁻¹ᵁ U')
    (s : Γ(Z, U)) (t : Γ(Y, V)) (he : g.appLE U V h s = t) :
    g.appLE U' V' h' (Z.presheaf.map (homOfLE hu).op s) =
      Y.presheaf.map (homOfLE hv).op t := by
  rw [← he, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- The hyperplane transition unit pulls back to the transition unit
of the chosen degree-N forms on their entire overlap. -/
theorem embedding_transition (i j : Fin (n+1)) :
    Units.map ((F.embedding hi x hx ht).appLE _ _
      (F.embedding_preimage_overlap hi x hx ht i j).ge).hom.toMonoidHom
      (Twist.transition (coord R i) (coord R j) inf_le_left inf_le_right) =
    Twist.transition (F.imageOne ⟨x i, hx i⟩) (F.imageOne ⟨x j, hx j⟩)
      inf_le_left inf_le_right := by
  apply Units.ext
  exact restrict_appLE (F.embedding hi x hx ht) inf_le_right inf_le_right _
    (F.embedding_preimage_overlap hi x hx ht i j).ge _ _ (F.embedding_ratio hi x hx ht i j)

end Cutting.Degeneration.Scaled

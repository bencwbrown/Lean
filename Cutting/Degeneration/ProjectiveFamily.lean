module

public import Cutting.Degeneration.VeroneseProj
public import Cutting.Degeneration.Theorem21Proj

/-!
# The projectivity step in Theorem 2.1

We apply the finite type theorem over the whole polynomial base. The
recession hypothesis identifies degree zero with the coefficient ring.
No choice of generators on individual fibres enters this argument.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

section Subalgebras

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
  (D : Subalgebra R T) (𝒜 : ℕ → Submodule R D) [GradedAlgebra 𝒜]

/-- Use the subalgebra presentation of the ray without changing the grading. -/
abbrev subProjScheme := Proj 𝒜

abbrev subVeroneseEmbeddings := VeroneseEmbeddings (R := R) (B := ↥D) 𝒜

theorem subProj_embeddings [Algebra.FiniteType R D]
    (h₀ : Function.Bijective (algebraMap R (𝒜 0))) :
    subVeroneseEmbeddings D 𝒜 ∧ ProjectiveOver (subProj D 𝒜) :=
  ⟨veronese_embeddings (R := R) (B := ↥D) 𝒜 h₀, projToBase_projective (R := R) (B := ↥D) 𝒜 h₀⟩

end Subalgebras

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [Field K] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

set_option maxHeartbeats 500000

/-- The source scheme of the family over the affine line. -/
abbrev familyScheme :=
  @subProjScheme (Polynomial K) (Tagged (family A)) _ _ _
    (ray (family A) L lam d (axis_linear _ _)) (familyGrade A L lam d)
    (rayGradedAlgebra (family A) L lam d (axis_linear _ _))

/-- All positive multiples of one degree give embeddings by homogeneous coordinates. -/
abbrev familyEmbeddings :=
  @subVeroneseEmbeddings (Polynomial K) (Tagged (family A)) _ _ _
    (ray (family A) L lam d (axis_linear _ _)) (familyGrade A L lam d)
    (rayGradedAlgebra (family A) L lam d (axis_linear _ _))

variable (hb : ∀ x y, (∀ i, (lam + L x) i ≤ (lam + L y) i) → x = y)

include hb in
theorem projFamily_veronese :
    familyEmbeddings A L lam d ∧ ProjectiveOver (projFamily A L lam d) := by
  have h := @subProj_embeddings (Polynomial K) (Tagged (family A)) _ _ _
    (ray (family A) L lam d (axis_linear _ _)) (familyGrade A L lam d)
    (rayGradedAlgebra (family A) L lam d (axis_linear _ _))
    (ray_finiteType (family A) L lam d (axis_linear _ _))
    (rayGrade_zero_bijective (family A) L lam d (axis_linear _ _) hb)
  exact h

include hb in
/-- A closed immersion of the total scheme over the affine parameter line. -/
theorem projFamily_projective :
    ∃ (n : ℕ) (j : familyScheme A L lam d ⟶ projectiveSpace (Polynomial K) n),
      IsClosedImmersion j ∧ j ≫ projectiveSpaceToBase (Polynomial K) n = projFamily A L lam d :=
  (projFamily_veronese A L lam d hb).2

include hb in
/-- Applying the same argument to the specialised graded algebra and
transporting along the pullback isomorphism proves projectivity of every fibre. -/
theorem fibre_projective (t : K) : ProjectiveOver (fibreToBase A L lam d t) := by
  have hL : Function.Injective L := fun x y hxy => hb x y (by rw [hxy]; exact fun _ => le_rfl)
  have h := @subProj_embeddings K (Tagged (axis A t)) _ _ _
    (ray (axis A t) L lam d (axis_linear A t)) (fibreGrade A L lam d t)
    (rayGradedAlgebra (axis A t) L lam d (axis_linear A t))
    (ray_finiteType (axis A t) L lam d (axis_linear A t))
    (rayGrade_zero_bijective (axis A t) L lam d (axis_linear A t) hb)
  let p := fibre_isPullback A L lam d hL t
  exact ProjectiveOver.of_iso p.isoPullback.symm p.isoPullback_inv_snd h.2

/-- The scheme conclusions under the bounded real-region hypotheses of the draft.
The torus statement records translations by K-points as scheme automorphisms. -/
theorem theorem21_projective {κ : Type} (lift : M → κ → ℝ) (hi : Function.Injective lift)
    (hs : Submodule.span ℝ (Set.range lift) = ⊤)
    (U : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hU : ∀ x i, U (lift x) i = (L x i : ℝ))
    (hd : 0 < d) (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ B : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ B) :
    Flat (projFamily A L lam d) ∧ ProjectiveOver (projFamily A L lam d) ∧
    familyEmbeddings A L lam d ∧ (∀ t : K, ProjectiveOver (fibreToBase A L lam d t)) ∧
    AlgebraicGeometry.IsIntegral (schemeFibre A L lam d 0) ∧
    NormalStalks (schemeFibre A L lam d 0) ∧
    HasTorusTranslations (fibreToBase A L lam d 0) (M × (Fin (r+1) → ℤ)) := by
  have hn := Cutting.Hypertoric.incomparable_of_bounded_region (fun x => lam + L x)
    lift hi U (fun i => (lam i : ℝ)) (by intro x i; rw [Pi.add_apply, Int.cast_add, hU, add_comm])
    hne hbox
  obtain ⟨hf, _, _, hi', hnorm, ht⟩ := theorem21_bounded A L lam d lift hi hs U hU hd hne hbox
  obtain ⟨he, hp⟩ := projFamily_veronese A L lam d hn
  exact ⟨hf, hp, he, fibre_projective A L lam d hn, hi', hnorm, ht⟩

end Cutting.Degeneration

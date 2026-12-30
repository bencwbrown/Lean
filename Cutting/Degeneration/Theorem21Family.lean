module

public import Cutting.Degeneration.ProjectiveFamily
public import Cutting.Degeneration.PuncturedProduct
public import Cutting.Degeneration.UnitCoordinates

/-!
# The family and its restriction in Theorem 2.1

Under the bounded real-region hypotheses the normalised family is flat
and projective. We record both scheme isomorphisms over their respective
bases, using the categorical fibre at one as the constant factor.
The torus assertion concerns translations by K-points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [Field K] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

set_option maxHeartbeats 1000000 in
/-- The scheme conclusions, including one product isomorphism over the full punctured line. -/
theorem theorem21_family {κ : Type} (lift : M → κ → ℝ) (hi : Function.Injective lift)
    (hs : Submodule.span ℝ (Set.range lift) = ⊤)
    (U : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hU : ∀ x i, U (lift x) i = (L x i : ℝ))
    (hd : 0 < d) (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ B : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ B) :
    Flat (projFamily A L lam d) ∧ ProjectiveOver (projFamily A L lam d) ∧
    familyEmbeddings A L lam d ∧ (∀ t : K, ProjectiveOver (fibreToBase A L lam d t)) ∧
    (∃ e : puncturedFamily A L lam d ≅ constantFamily A L lam d,
      e.hom ≫ constantProjection A L lam d = puncturedProjection A L lam d) ∧
    (∃ e : schemeFibre A L lam d 0 ≅ Proj (coneGrade L lam d (r+1) K),
      e.hom ≫ projToBase (coneGrade L lam d (r+1) K) = fibreToBase A L lam d 0) ∧
    AlgebraicGeometry.IsIntegral (schemeFibre A L lam d 0) ∧
    NormalStalks (schemeFibre A L lam d 0) ∧
    HasTorusTranslations (fibreToBase A L lam d 0) (M × (Fin (r+1) → ℤ)) := by
  have hb := Cutting.Hypertoric.incomparable_of_bounded_region (fun x => lam + L x)
    lift hi U (fun i => (lam i : ℝ)) (by intro x i; rw [Pi.add_apply, Int.cast_add, hU, add_comm])
    hne hbox
  have hL : Function.Injective L := fun x y hxy => hb x y (by rw [hxy]; exact fun _ => le_rfl)
  obtain ⟨hf, hp, he, ht, h₀⟩ := theorem21_projective A L lam d lift hi hs U hU hd hne hbox
  exact ⟨hf, hp, he, ht,
    ⟨puncturedProductIso A L lam d hL, puncturedProductIso_over A L lam d hL⟩,
    ⟨centralFibreIso A L lam d hL, centralFibreIso_over A L lam d hL⟩, h₀⟩

end Cutting.Degeneration

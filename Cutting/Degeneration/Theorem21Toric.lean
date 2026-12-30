module

public import Cutting.Degeneration.CentralAction
public import Cutting.Degeneration.ProjectivePlaneProj

/-!
# The axial degeneration with a normal toric central fibre

Here the action and the equivariance of the open immersion are morphisms
of schemes. The field may be finite. The hypotheses on the real region
supply the lattice injection and a strict monomial in some tensor degree.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [Field K] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

set_option maxHeartbeats 1000000 in
/-- The scheme assertions with a split torus action on the central fibre. -/
theorem theorem21_toric {κ : Type} (lift : M → κ → ℝ) (hi : Function.Injective lift)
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
    NormalToricOver (fibreToBase A L lam d 0) (M × (Fin (r+1) → ℤ)) := by
  obtain ⟨hf, hp, he, ht, hu, hc, _⟩ := theorem21_family A L lam d lift hi hs U hU hd hne hbox
  refine ⟨hf, hp, he, ht, hu, hc, ?_⟩
  have hb := Cutting.Hypertoric.incomparable_of_bounded_region (fun x => lam + L x)
    lift hi U (fun i => (lam i : ℝ)) (by intro x i; rw [Pi.add_apply, Int.cast_add, hU, add_comm])
    hne hbox
  have hL : Function.Injective L := fun x y hxy => hb x y (by rw [hxy]; exact fun _ => le_rfl)
  obtain ⟨p, hp'⟩ := hne
  have hm : p ∈ Submodule.span ℝ (Set.range lift) := by rw [hs]; trivial
  obtain ⟨b, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  apply centralFibre_normalToric A L lam d hL hd b.support b
  intro i
  simpa only [Finsupp.sum, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hU, add_comm] using hp' i

namespace ProjectivePlane

/-- Example 2.2 has a dense orbit of the four-dimensional torus, with
the open immersion defined by the degree-three label of z₃³ q y s₂. -/
theorem central_action (A : Fin 3 → Fin 1 → K) :
    ∃ p : labelCone normals (lift 1) 1 2, p.val = (3, 0, fun _ => 1) ∧
    ∃ hp : StrictLabel normals (lift 1) 1 2 p,
      (centralDenseTorusAction A normals (lift 1) 1 normals_injective p hp).act =
        centralTorusAction A normals (lift 1) 1 normals_injective := by
  obtain ⟨p, h, hp⟩ := strict_degree_three
  exact ⟨p, h, hp, rfl⟩

end ProjectivePlane

end Cutting.Degeneration

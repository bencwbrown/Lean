module

public import Cutting.Degeneration.Graded
public import Cutting.Degeneration.Trivialization

/-!
# The punctured family of ray algebras

The coefficient isomorphism over a unit parameter preserves every
prescribed piece. Extending it through the tensor-degree tags and
restricting to the ray therefore preserves the full multiplication.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {ι M R : Type} [CommRing R] {r : ℕ} (A : ι → Fin r → R) (u : Rˣ)

/-- Change the parameter in the coefficients, leaving all tags fixed. -/
def puncturedTaggedEquiv : Tagged (axis A 1) ≃ₐ[R] Tagged (axis A (u : R)) :=
  AddMonoidAlgebra.mapAlgEquiv R ℕ (puncturedAlgEquiv A u)

@[simp] theorem puncturedTaggedEquiv_single (m : ℕ) (a : PairRing (axis A 1)) :
    puncturedTaggedEquiv A u (AddMonoidAlgebra.single m a) =
      AddMonoidAlgebra.single m (puncturedEquiv A u a) :=
  AddMonoidAlgebra.mapAlgHom_single (puncturedAlgEquiv A u).toAlgHom m a

variable [Fintype ι] [AddCommGroup M] (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

/-- Each tagged generator has a preimage with the same degree and weight. -/
theorem puncturedTaggedEquiv_generators :
    puncturedTaggedEquiv A u '' generators (axis A 1) L lam d =
      generators (axis A (u : R)) L lam d := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨m, x, a, ha, rfl⟩, rfl⟩
    refine ⟨m, x, puncturedEquiv A u a, ?_, (puncturedTaggedEquiv_single A u m a).symm⟩
    rw [← puncturedEquiv_map_piece A u]
    exact Submodule.mem_map.mpr ⟨a, ha, rfl⟩
  · rintro _ ⟨m, x, b, hb, rfl⟩
    rw [← puncturedEquiv_map_piece A u] at hb
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hb
    exact ⟨_, ⟨m, x, a, ha, rfl⟩, puncturedTaggedEquiv_single A u m a⟩

theorem puncturedTaggedEquiv_map_ray :
    (ray _ L lam d (axis_linear A 1)).map (puncturedTaggedEquiv A u).toAlgHom =
      ray _ L lam d (axis_linear A (u : R)) := by
  apply Subalgebra.toSubmodule_injective
  rw [Subalgebra.map_toSubmodule]
  change Submodule.map (puncturedTaggedEquiv A u).toAlgHom.toLinearMap
    (raySpan (axis A 1) L lam d) = raySpan (axis A (u : R)) L lam d
  rw [raySpan, raySpan, Submodule.map_span]
  exact congrArg (Submodule.span R) (puncturedTaggedEquiv_generators A u L lam d)

/-- The punctured trivialisation as a single algebra equivalence on the
ray, over an arbitrary commutative base ring. -/
def puncturedRayEquiv :
    ray _ L lam d (axis_linear A 1) ≃ₐ[R] ray _ L lam d (axis_linear A (u : R)) :=
  ((puncturedTaggedEquiv A u).subalgebraMap _).trans
    (Subalgebra.equivOfEq _ _ (puncturedTaggedEquiv_map_ray A u L lam d))

@[simp] theorem puncturedRayEquiv_apply (x : ray _ L lam d (axis_linear A 1)) :
    (puncturedRayEquiv A u L lam d x).val = puncturedTaggedEquiv A u x.val := rfl

end Cutting.Degeneration

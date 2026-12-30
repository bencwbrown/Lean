module

public import Cutting.Degeneration.DegreeCover

/-!
# Monomial charts of the central fibre

Specialising the family's cover preserves the tensor degree. At a point
of the central fibre, some monomial of any nonvanishing homogeneous
polynomial must itself be nonvanishing. This gives a cover by charts
whose defining equations are torus eigenvectors.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AddMonoidAlgebra
namespace Cutting.Degeneration

/-- Pull back the degree-N opens along the map of projective spectra. -/
theorem coversDegree_map {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (g : 𝒜 →+*ᵍ ℬ) (hg : ontoGrades g)
    {N : ℕ} (hc : CoversDegree 𝒜 N) : CoversDegree ℬ N := by
  intro x
  obtain ⟨a, ha⟩ := hc (Proj.map g (ontoGrades_irrelevant g hg) x)
  refine ⟨⟨g a.val, g.map_mem a.property⟩, ?_⟩
  change x ∈ Proj.basicOpen ℬ (g a.val)
  rw [← Proj.map_preimage_basicOpen g (ontoGrades_irrelevant g hg)]
  exact ha

private theorem coversDegree_subMap {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (D : Subalgebra R T) (𝒜 : ℕ → Submodule R D) [GradedAlgebra 𝒜]
    {S B : Type} [CommRing S] [CommRing B] [Algebra S B]
    (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] (g : 𝒜 →+*ᵍ ℬ)
    (hg : ∀ (i : ℕ) (b : B), b ∈ ℬ i → ∃ a, a ∈ 𝒜 i ∧ g a = b)
    (N : ℕ) (hc : CoversDegree (R := R) (A := ↥D) 𝒜 N) : CoversDegree ℬ N :=
  coversDegree_map (R := R) (S := S) (A := ↥D) (B := B) (𝒜 := 𝒜) (ℬ := ℬ) g hg hc

variable {ι M : Type} [AddCommGroup M]

/-- In the cone algebra one can always use monomials in the same degree. -/
theorem monomial_cover (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d n : ℕ) (K : Type)
    [CommRing K] (N : ℕ) (hc : CoversDegree (coneGrade L lam d n K) N) :
    ∀ x : Proj (coneGrade L lam d n K),
      ∃ a : {a : labelCone L lam d n // a.val.1.toNat = N},
        x ∈ Proj.basicOpen (coneGrade L lam d n K) (single a.val 1) := by
  intro x
  obtain ⟨f, hf⟩ := hc x
  have hd := (mem_coneGrade L lam d n K N f.val).mp f.property
  by_contra! h
  apply hf
  change f.val ∈ x.asHomogeneousIdeal.toIdeal
  rw [← sum_coeff_single f.val]
  refine Ideal.sum_mem _ fun p hp => ?_
  have hm : single p (1 : K) ∈ x.asHomogeneousIdeal.toIdeal :=
    not_not.mp (h ⟨p, hd p (Finsupp.mem_support_iff.mp hp)⟩)
  simpa only [single_mul_single, zero_add, mul_one] using
    Ideal.mul_mem_left _ (single 0 (f.val.coeff p)) hm

set_option maxHeartbeats 500000 in
/-- The degree-N cover of the family supplies monomial charts of degree
N on the central cone model, via the specialisation at zero. -/
theorem family_monomial_cover [Fintype ι] {K : Type} [Field K] {r : ℕ}
    (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)
    (hL : Function.Injective L) (N : ℕ)
    (hc : @CoversDegree (Polynomial K) (ray (family A) L lam d (axis_linear _ _)) _ _ _
      (familyGrade A L lam d) (rayGradedAlgebra (family A) L lam d (axis_linear _ _)) N) :
    ∀ x : Proj (coneGrade L lam d (r+1) K),
      ∃ a : {a : labelCone L lam d (r+1) // a.val.1.toNat = N},
        x ∈ Proj.basicOpen (coneGrade L lam d (r+1) K) (single a.val 1) :=
  monomial_cover L lam d (r+1) K N
    (@coversDegree_subMap (Polynomial K) (Tagged (family A)) _ _ _
      (ray (family A) L lam d (axis_linear _ _)) (familyGrade A L lam d)
      (rayGradedAlgebra (family A) L lam d (axis_linear _ _)) K
      (AddMonoidAlgebra K (labelCone L lam d (r+1))) _ _ _
      (coneGrade L lam d (r+1) K) inferInstance
      (centralEval A L lam d hL) (centralEval_surj A L lam d hL) N hc)

end Cutting.Degeneration

module

public import Cutting.Degeneration.EmbeddingRatios
public import Cutting.Degeneration.TwistRestriction
public import Cutting.Degeneration.MonomialCover

/-!
# A common polarising degree for the family and its central fibre

We use one divisibility bound for the closed immersion, the frame cover
and the reconstruction of sections. The specialisation is taken along
the top arrow of the scheme pullback square at zero.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration

section Graded

variable {R A S B I : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra S B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (g : 𝒜 →+*ᵍ ℬ)

/-- The degree-N twist is given by the hyperplane coordinates of
a closed immersion. On the fibre the chosen frames cover, their ratios
are restrictions, and every tensor power has the predicted sections. -/
structure PolarisingDegree (π : Proj ℬ ⟶ Proj 𝒜) (N : ℕ) (hN : 0 < N) (f : I → ℬ N) :
    Prop where
  embedding : (veroneseScaled 𝒜 N hN).EmbedsBy (veroneseScaled_injective 𝒜 N hN)
  family_cover : CoversDegree 𝒜 N
  fibre_cover : ∀ x : Proj ℬ, ∃ i, x ∈ Twist.chart f i
  restriction : Twist.Restricts g π f
  complete_sections : ∀ m, Function.Bijective (Twist.ofForm f m)

theorem polarisingDegree_of_quotient (hg : ontoGrades g) (N : ℕ) (hN : 0 < N) (f : I → ℬ N)
    (he : (veroneseScaled 𝒜 N hN).EmbedsBy (veroneseScaled_injective 𝒜 N hN))
    (hc : CoversDegree 𝒜 N) (hf : ∀ x : Proj ℬ, ∃ i, x ∈ Twist.chart f i)
    (hb : ∀ m, Function.Bijective (Twist.ofForm f m)) :
    PolarisingDegree g (Proj.map g (ontoGrades_irrelevant g hg)) N hN f :=
  ⟨he, hc, hf, Twist.restricts_of_surjective g hg f (fun m => (hb m).2), hb⟩

end Graded

section Subalgebra

variable {R T S B : Type} [CommRing R] [CommRing T] [CommRing S] [CommRing B]
  [Algebra R T] [Algebra S B] (D : Subalgebra R T)
  (𝒜 : ℕ → Submodule R D) [GradedAlgebra 𝒜]
  (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] (g : 𝒜 →+*ᵍ ℬ)
  (hg : ∀ (i : ℕ) (b : B), b ∈ ℬ i → ∃ a, a ∈ 𝒜 i ∧ g a = b)

abbrev subPolarisation {I : Type} (π : Proj ℬ ⟶ subProjScheme D 𝒜)
    (N : ℕ) (hN : 0 < N) (f : I → ℬ N) :=
  PolarisingDegree (R := R) (A := ↥D) (𝒜 := 𝒜) (ℬ := ℬ) g π N hN f

theorem subPolarising {I : ℕ → Type} (f : ∀ N, I N → ℬ N)
    (e : R →+* S) (hs : Function.Surjective e)
    (he : ∀ r, g (algebraMap R D r) = algebraMap S B (e r))
    (p : R) (hp : e p = 0)
    (hk : ∀ (i : ℕ) (a : D), a ∈ 𝒜 i → g a = 0 → ∃ b, b ∈ 𝒜 i ∧ a = p • b)
    [Algebra.FiniteType R D] (h₀ : Function.Bijective (algebraMap R (𝒜 0)))
    (hf : ∀ N, CoversDegree (R := R) (A := ↥D) 𝒜 N → ∀ x : Proj ℬ, ∃ i, x ∈ Twist.chart (f N) i)
    (hb : ∃ H : ℕ, 0 < H ∧ ∀ N : ℕ, 0 < N → H ∣ N →
      ∀ m, Function.Bijective (Twist.ofForm (f N) m)) :
    ∃ P : ℕ, 0 < P ∧ ∀ (N : ℕ) (hN : 0 < N), P ∣ N →
      subPolarisation D 𝒜 ℬ g (subProjSquare D 𝒜 ℬ g e hs he hg p hp hk).val N hN (f N) := by
  obtain ⟨E, hE, hem⟩ := (subProj_embeddings D 𝒜 h₀).1
  obtain ⟨C, hC, hc⟩ := exists_coversDegree (R := R) (B := ↥D) 𝒜 h₀
  obtain ⟨H, hH, hb⟩ := hb
  refine ⟨E * C * H, Nat.mul_pos (Nat.mul_pos hE hC) hH, fun N hN hdiv => ?_⟩
  have hec := (dvd_mul_right (E * C) H).trans hdiv
  have hcov := hc N hN ((dvd_mul_left C E).trans hec)
  exact polarisingDegree_of_quotient (R := R) (A := ↥D) (𝒜 := 𝒜) (ℬ := ℬ) g hg N hN (f N)
    (hem N hN ((dvd_mul_right E C).trans hec)) hcov (hf N hcov)
    (hb N hN ((dvd_mul_left H (E*C)).trans hdiv))

end Subalgebra

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [Field K] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

set_option maxHeartbeats 750000

/-- The concrete degree-N comparison for the axial degeneration. -/
abbrev familyPolarisation (hL : Function.Injective L) (N : ℕ) (hN : 0 < N) :=
  @subPolarisation (Polynomial K) (Tagged (family A)) K
    (AddMonoidAlgebra K (labelCone L lam d (r+1))) _ _ _ _ _ _
    (ray (family A) L lam d (axis_linear _ _)) (familyGrade A L lam d)
    (rayGradedAlgebra (family A) L lam d (axis_linear _ _))
    (coneGrade L lam d (r+1) K) inferInstance (centralEval A L lam d hL) _
    (centralSquare A L lam d hL).val N hN
    (coneSectionMonomial L lam d (r+1) K N)

/-- The bound does not depend on the power m, nor on the point
of the base. Only the section comparison is specific to the fibre at zero. -/
theorem family_polarisation (hL : Function.Injective L)
    (hb : ∀ x y, (∀ i, (lam + L x) i ≤ (lam + L y) i) → x = y)
    (p : labelCone L lam d (r+1)) (hp : StrictLabel L lam d (r+1) p) :
    ∃ D : ℕ, 0 < D ∧ ∀ (N : ℕ) (hN : 0 < N), D ∣ N →
      familyPolarisation A L lam d hL N hN := by
  have result := @subPolarising (Polynomial K) (Tagged (family A)) K
    (AddMonoidAlgebra K (labelCone L lam d (r+1))) _ _ _ _ _ _
    (ray (family A) L lam d (axis_linear _ _)) (familyGrade A L lam d)
    (rayGradedAlgebra (family A) L lam d (axis_linear _ _))
    (coneGrade L lam d (r+1) K) inferInstance (centralEval A L lam d hL)
    (centralEval_surj A L lam d hL) (fun N => {a : labelCone L lam d (r+1) // a.val.1.toNat = N})
    (coneSectionMonomial L lam d (r+1) K)
    (Polynomial.evalRingHom 0) (eval_onto 0) (centralEval_scalar A L lam d hL)
    Polynomial.X (by simp) (centralEval_ker A L lam d hL)
    (ray_finiteType (family A) L lam d (axis_linear _ _))
    (rayGrade_zero_bijective (family A) L lam d (axis_linear _ _) hb)
    (family_monomial_cover A L lam d hL)
    (exists_cone_section_bijection L lam d (r+1) K hL p hp)
  exact result

end Cutting.Degeneration

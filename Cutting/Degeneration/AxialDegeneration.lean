module

public import Cutting.Degeneration.Theorem21
public import Cutting.Degeneration.Theorem21Toric
public import Cutting.Degeneration.SemiInvariants
public import Cutting.Degeneration.PolytopeDilation
public import Cutting.Degeneration.Polarisation

/-!
# Theorem 2.1 in split coordinates

The input matrix describes the transverse linear forms after choosing
the axis and rescaling the paired variables. The constant factor of the
product is the fibre at one. The polarisation uses ordinary line bundles
in sufficiently divisible degrees on the coarse projective spectra.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Cutting.Hypertoric
namespace Cutting.Degeneration

variable {ι M K κ : Type} [Fintype ι] [AddCommGroup M] [Field K] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)
  (lift : M → κ → ℝ) (U : (κ → ℝ) →ₗ[ℝ] (ι → ℝ))

set_option maxHeartbeats 1000000

/-- Conclusions for the normalised semi-invariant algebra and its Proj.
The last field includes the hyperplane comparison and the full section
calculation in every power of each sufficiently divisible twist. -/
structure AxialDegeneration : Prop where
  semi_invariants : ∀ f : Tagged (family A), f ∈ totalRay A L lam d ↔
    ∀ m : ℕ, f.coeff m ∈ pairSemiInvariants (family A) L (axis_linear _ _)
      (cuttingWeight L ((m : ℤ) • lam) (m*d))
  flat : Flat (projFamily A L lam d)
  projective : ProjectiveOver (projFamily A L lam d)
  product : ∃ e : puncturedFamily A L lam d ≅ constantFamily A L lam d,
    e.hom ≫ constantProjection A L lam d = puncturedProjection A L lam d
  central : ∃ e : schemeFibre A L lam d 0 ≅ Proj (coneGrade L lam d (r+1) K),
    e.hom ≫ projToBase (coneGrade L lam d (r+1) K) = fibreToBase A L lam d 0
  toric : NormalToricOver (fibreToBase A L lam d 0) (torusLattice M (r+1))
  preserves_labels : ∀ (t : K) (m : ℕ) (x : M) (h : ℕ),
    let β := labelWeight L lam m x
    ∀ k : FixedAuxIndex r (slack β) (m*d) h,
      specialize A t (auxBasis (family A) β (m*d) h k).val =
        (auxBasis (axis A t) β (m*d) h k).val
  multiplicity : ∀ (t : K) (m : ℕ) (x : M),
    let β := labelWeight L lam m x
    Module.finrank K (piece (axis A t) β (m*d)) =
      if slack β ≤ m*d then (m*d - slack β + (r+1)).choose (r+1) else 0
  fixed_y : ∀ (t : K) (m : ℕ) (x : M) (h : ℕ),
    let β := labelWeight L lam m x
    Module.finrank K (auxPiece (axis A t) β (m*d) h) =
      if slack β + h ≤ m*d then (m*d - slack β - h + r).choose r else 0
  weights : ∀ (N : ℕ) (hN : 0 < N) (m : ℕ), 0 < m → ∀ v : torusLattice M (r+1),
    veroneseWeight L lam d (r+1) K N hN m v ↔
      ((↑(m*N) : ℝ)⁻¹ • lift v.1, fun j => (v.2 j : ℝ) / ↑(m*N)) ∈
        cutPolytope U lam d (r+1)
  polarisation : ∃ hL : Function.Injective L, ∃ D : ℕ, 0 < D ∧
    ∀ (N : ℕ) (hN : 0 < N), D ∣ N → familyPolarisation A L lam d hL N hN

/-- The bounded nonempty base region supplies both the injection on
characters and the strict label used on the dense torus. -/
theorem theorem21 (hi : Function.Injective lift)
    (hs : Submodule.span ℝ (Set.range lift) = ⊤)
    (hU : ∀ x i, U (lift x) i = (L x i : ℝ)) (hd : 0 < d)
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ B : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ B) :
    AxialDegeneration A L lam d lift U := by
  have hb := incomparable_of_bounded_region (fun x => lam + L x)
    lift hi U (fun i => (lam i : ℝ)) (by intro x i; rw [Pi.add_apply, Int.cast_add, hU, add_comm])
    hne hbox
  have hL : Function.Injective L := fun x y hxy => hb x y (by rw [hxy]; exact fun _ => le_rfl)
  obtain ⟨hf, hp, _, _, hu, hc, ht⟩ := theorem21_toric A L lam d lift hi hs U hU hd hne hbox
  obtain ⟨_, _, _, _, _, hr, hy⟩ := theorem21_algebra A L lam d hL
  refine ⟨mem_ray_iff_semiInvariant (family A) L lam d (axis_linear _ _),
    hf, hp, hu, hc, ht, fun t m x h => specialize_auxBasis (labelWeight L lam m x)
      (m*d) h A t, hr, hy, fun N hN m hm v =>
        veroneseWeight_iff_cutPolytope L lam d (r+1) K N hN m v lift U hU hm, hL, ?_⟩
  obtain ⟨p, hp'⟩ := hne
  have hm : p ∈ Submodule.span ℝ (Set.range lift) := by rw [hs]; trivial
  obtain ⟨b, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  obtain ⟨q, hq⟩ := strictLabel_exists L lam d (r+1) hd b.support b (by
    intro i
    simpa only [Finsupp.sum, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hU, add_comm] using hp' i)
  exact family_polarisation A L lam d hL hb q hq

end Cutting.Degeneration

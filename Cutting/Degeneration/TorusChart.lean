module

public import Cutting.Degeneration.TorusCoordinates
public import Cutting.Degeneration.AwayMap

/-!
# The torus chart of the central fibre

On the standard open of an interior monomial the degree tag can be
forgotten. The character of a monomial fraction is the difference of
the two remaining exponent vectors. Every character occurs by translating
its weight by a sufficiently large multiple of the denominator label.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open HomogeneousLocalization AddMonoidAlgebra

variable {ι M : Type} [Fintype ι] [AddCommGroup M] (K : Type) [CommRing K]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℤ) (n : ℕ)
  (𝒞 : ℕ → Submodule K (AddMonoidAlgebra K (labelCone L lam d n))) [GradedAlgebra 𝒞]
  (h𝒞 : ∀ m x, x ∈ 𝒞 m ↔ ∀ a, x.coeff a ≠ 0 → a.val.1.toNat = m)
  (p : labelCone L lam d n)

omit [Fintype ι] in
/-- On a monomial fraction the map subtracts the denominator exponent. -/
theorem torusLift_monomial (r : ℕ) (a : labelCone L lam d n) (c : K)
    (ha : single a c ∈ 𝒞 (r • p.val.1.toNat)) :
    awayLiftHom 𝒞 (torusMap L lam d n K) (torusMap_unit L lam d n K p)
      (Away.mk 𝒞 (cone_single_mem L lam d n K 𝒞 h𝒞 p 1) r (single a c) ha) =
      single (a.val.2 - r • p.val.2) c := by
  apply ((torusMap_unit L lam d n K p).pow r).mul_right_cancel
  rw [awayLiftHom_mk, torusMap_single, torusMap_single, single_pow, one_pow,
    single_mul_single, sub_add_cancel, mul_one]

include h𝒞 in
theorem torusLift_surjective (hp : StrictLabel L lam d n p) :
    Function.Surjective (awayLiftHom 𝒞 (torusMap L lam d n K) (torusMap_unit L lam d n K p)) := by
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single z c =>
    obtain ⟨r, a, hdeg, hz⟩ := strictLabel_numerator L lam d n p hp z
    have ha : single a c ∈ 𝒞 (r • p.val.1.toNat) := by
      rw [← hdeg]
      exact cone_single_mem L lam d n K 𝒞 h𝒞 a c
    refine ⟨_, (torusLift_monomial K L lam d n 𝒞 h𝒞 p r a c ha).trans ?_⟩
    rw [hz, add_sub_cancel_right]

/-- The coordinate ring of the standard open is the group algebra of the
residual lattice together with all retained exponent directions. -/
def torusChart (h𝒞 : ∀ m x, x ∈ 𝒞 m ↔ ∀ a, x.coeff a ≠ 0 → a.val.1.toNat = m)
    (p : labelCone L lam d n) (hp : StrictLabel L lam d n p) :
    let alg := ((fromZeroRingHom 𝒞 (Submonoid.powers (single p 1))).comp
      (algebraMap K (𝒞 0))).toAlgebra
    let _ := alg.toSMul
    Away 𝒞 (single p 1) ≃ₐ[K] AddMonoidAlgebra K (M × (Fin n → ℤ)) := by
  intro alg act
  let φ := torusMap L lam d n K
  have hu : IsUnit (φ (single p 1)) := torusMap_unit L lam d n K p
  let ψ : Away 𝒞 (single p 1) →ₐ[K] AddMonoidAlgebra K (M × (Fin n → ℤ)) :=
    { toRingHom := awayLiftHom 𝒞 φ hu
      commutes' := awayLiftHom_scalar 𝒞 φ hu }
  exact AlgEquiv.ofBijective ψ
    ⟨awayLiftHom_injective 𝒞 φ hu (torusMap_injOn L lam d n K 𝒞 h𝒞),
      torusLift_surjective K L lam d n 𝒞 h𝒞 p hp⟩

/-- The stated character formula holds for the algebra equivalence itself. -/
theorem torusChart_monomial (hp : StrictLabel L lam d n p)
    (r : ℕ) (a : labelCone L lam d n) (c : K)
    (ha : single a c ∈ 𝒞 (r • p.val.1.toNat)) :
    torusChart K L lam d n 𝒞 h𝒞 p hp
      (Away.mk 𝒞 (cone_single_mem L lam d n K 𝒞 h𝒞 p 1) r (single a c) ha) =
      single (a.val.2 - r • p.val.2) c :=
  torusLift_monomial K L lam d n 𝒞 h𝒞 p r a c ha

end Cutting.Degeneration

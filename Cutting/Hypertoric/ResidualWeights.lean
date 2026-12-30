module

public import Cutting.Hypertoric.FilteredQuotient
public import Cutting.Hypertoric.Lattice
public import Cutting.Hypertoric.Support
public import Cutting.Hypertoric.WeightSum

/-!
# Residual-weight multiplicities (Part II, Theorem 6.1)

The ambient space here is the quotient of the original polynomial ring.
Starting with the semi-invariant condition before quotienting, we separate
the summands by projections on the quotient itself. The identification with
geometric sections belongs to §5.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Projection onto the weight ℓ descends because extracting a coefficient
from JP gives an element of J. -/
def weightProjector (J : Ideal (MvPolynomial ι K)) (ℓ : ι → ℤ) :
    Module.End K (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :=
  ((extendedIdeal J).restrictScalars K).liftQ
    ((weightClass J ℓ).comp (extractWeight K ℓ)) (by
      intro p hp
      exact (weightClass_zero_iff J ℓ _).mpr (extract_mem_ideal J ℓ hp))

theorem weightProjector_class (J : Ideal (MvPolynomial ι K)) (ℓ ℓ' : ι → ℤ)
    (f : MvPolynomial ι K) :
    weightProjector J ℓ (weightClass J ℓ' f) =
      weightClass J ℓ (extractWeight K ℓ (insertWeight K ℓ' f)) := rfl

theorem weightProjector_fix (J : Ideal (MvPolynomial ι K)) (d : ℕ) (ℓ : ι → ℤ) :
    ∀ v ∈ filteredWeight J ℓ d, weightProjector J ℓ v = v := by
  rw [filteredWeight_eq_map]
  rintro _ ⟨f, _, rfl⟩
  rw [weightProjector_class, extract_insert]

theorem weightProjector_kill (J : Ideal (MvPolynomial ι K)) (d : ℕ)
    {ℓ ℓ' : ι → ℤ} (h : ℓ ≠ ℓ') :
    ∀ v ∈ filteredWeight J ℓ' d, weightProjector J ℓ v = 0 := by
  rw [filteredWeight_eq_map]
  rintro _ ⟨f, -, rfl⟩
  rw [weightProjector_class]
  have hz : extractWeight K ℓ (insertWeight K ℓ' f) = 0 := by
    induction f using MvPolynomial.induction_on' with
    | monomial m a => simp [extractWeight_monomial, difference_add, Ne.symm h]
    | add f g hf hg => simp only [map_add, hf, hg, add_zero]
  rw [hz, map_zero]

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The image in P / JP of all monomials with the required reducing character
and fibre-rotation weight at most d. No residual splitting enters the definition. -/
def filteredSemiInvariant (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y)
    (lam : ι → ℤ) (d : ℕ) : Submodule K (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :=
  (restrictSupport K {m | iota (difference m) = iota lam ∧ rotationDegree m ≤ d}).map
    (Ideal.Quotient.mkₐ K (extendedIdeal J)).toLinearMap

/-- Negative fibre-rotation degrees have zero image, even before restricting the character. -/
theorem negative_rotation (J : Ideal (MvPolynomial ι K)) {b : ℤ} (hb : b < 0) :
    (restrictSupport K {m : (ι ⊕ ι) →₀ ℕ | (rotationDegree m : ℤ) = b}).map
      (Ideal.Quotient.mkₐ K (extendedIdeal J)).toLinearMap = ⊥ := by
  have he : {m : (ι ⊕ ι) →₀ ℕ | (rotationDegree m : ℤ) = b} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
    omega
  rw [he, restrictSupport_eq_span, Set.image_empty, Submodule.span_empty, Submodule.map_bot]

variable (π : X →+ (ι → ℤ)) (iota : (ι → ℤ) →+ Y)
  (hπ : Function.Injective π) (hex : π.range = iota.ker)
  (lam : ι → ℤ) (d : ℕ)

include hπ hex in
theorem filteredSemiInvariant_decomposition (J : Ideal (MvPolynomial ι K)) :
    filteredSemiInvariant J iota lam d = ⨆ x, filteredWeight J (lam + π x) d := by
  rw [filteredSemiInvariant, filteredSemiInvariant_eq_iSup K π iota hπ hex lam d,
    Submodule.map_iSup]
  rfl

/-- A finite direct sum is expressed as the product over the finite support.
The coordinates of the map are the weight projections. -/
def residualDecomposition (J : Ideal (MvPolynomial ι K))
    (hs : {x | slack (lam + π x) ≤ d}.Finite) :
    filteredSemiInvariant J iota lam d ≃ₗ[K]
      ((x : ↥hs.toFinset) → ↥(filteredWeight J (lam + π x.val) d)) :=
  (LinearEquiv.ofEq _ _ (filteredSemiInvariant_decomposition π iota hπ hex lam d J)).trans
    (weightSumEquiv (fun x => filteredWeight J (lam + π x) d)
      (fun x => weightProjector J (lam + π x))
      (fun _ => weightProjector_fix J d _)
      (fun _ _ h => weightProjector_kill J d (fun he => h (hπ (add_left_cancel he))))
      hs (fun _ hx => filteredWeight_below J _ (Nat.lt_of_not_ge hx)))

variable {ρ : Type*} [Fintype ρ] {g : ρ → ι →₀ K} {n : ℕ}
  (hg : LinearIndependent K g) (hdim : Fintype.card ι = Fintype.card ρ + n)

include hg hdim in
theorem support_filteredWeight :
    Function.support (fun x => Module.finrank K (filteredWeight (momentIdeal g) (lam + π x) d)) =
      {x | slack (lam + π x) ≤ d} := by
  rw [← support_card_basisIndex (fun x => lam + π x) n d]
  simp only [finrank_filteredWeight hg hdim, card_basisIndex]

include hπ hex hg hdim in
theorem finiteDimensional_filteredSemiInvariant (hs : {x | slack (lam + π x) ≤ d}.Finite) :
    FiniteDimensional K (filteredSemiInvariant (momentIdeal g) iota lam d) := by
  let _ : ∀ x : ↥hs.toFinset, FiniteDimensional K (filteredWeight (momentIdeal g) (lam + π x.val) d) :=
    fun _ => finiteDimensional_filteredWeight hg hdim _ _
  exact (residualDecomposition π iota hπ hex lam d (momentIdeal g) hs).symm.finiteDimensional

include hπ hex hg hdim in
/-- The total dimension at any non-negative integral level. -/
theorem finrank_filteredSemiInvariant (hs : {x | slack (lam + π x) ≤ d}.Finite) :
    Module.finrank K (filteredSemiInvariant (momentIdeal g) iota lam d) =
      ∑ x ∈ hs.toFinset, (d - slack (lam + π x) + n).choose n := by
  let _ : ∀ x, FiniteDimensional K (filteredWeight (momentIdeal g) (lam + π x) d) :=
    fun _ => finiteDimensional_filteredWeight hg hdim _ _
  rw [filteredSemiInvariant_decomposition π iota hπ hex lam d, finrank_weightSum
    (fun x => filteredWeight (momentIdeal g) (lam + π x) d)
    (fun x => weightProjector (momentIdeal g) (lam + π x))
    (fun _ => weightProjector_fix _ d _)
    (fun _ _ h => weightProjector_kill _ d (fun he => h (hπ (add_left_cancel he))))
    hs (fun _ hx => filteredWeight_below _ _ (Nat.lt_of_not_ge hx))]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' : slack (lam + π x) ≤ d := hs.mem_toFinset.mp hx
  simp only [finrank_filteredWeight hg hdim, hx', ite_true]

end Cutting.Hypertoric

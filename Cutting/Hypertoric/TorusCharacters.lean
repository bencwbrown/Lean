module

public import Cutting.Hypertoric.ResidualWeights
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# Torus characters on the moment fibre (Part II, Proposition 5.1)

A point of the split torus evaluates a lattice character in the units of
the field. We use the pullback action, so the eigenvalue on zᵃwᵇ is the
evaluation at ι*(a − b). The projections to the finer exponent differences
survive the quotient. They allow us to lift a semi-invariant class to a
polynomial of the same character.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial Multiplicative

variable {ι K Y : Type*} [Field K] [AddCommGroup Y]

/-- Points of the torus distinguish the characters in its lattice. -/
def SeparatesWeights (K Y : Type*) [Field K] [AddCommGroup Y] : Prop :=
  ∀ a b : Y, (∀ t : Multiplicative Y →* Kˣ,
    (t (ofAdd a) : K) = (t (ofAdd b) : K)) → a = b

/-- For a free character lattice it suffices to test the point having 2
in one slot and 1 elsewhere. The powers of 2 are distinct already in ℚ. -/
theorem separatesWeights_pi (K ρ : Type*) [Field K] [CharZero K] :
    SeparatesWeights K (ρ → ℤ) := by
  intro a b h
  funext j
  let u : Kˣ := Units.mk0 ((2 : ℚ) : K) (by simp)
  let t : Multiplicative (ρ → ℤ) →* Kˣ :=
    { toFun := fun v => u ^ (v.toAdd j)
      map_one' := by simp
      map_mul' := by intro v w; simp only [toAdd_mul, Pi.add_apply, zpow_add] }
  have ht : ((u ^ a j : Kˣ) : K) = ((u ^ b j : Kˣ) : K) := h t
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at ht
  apply zpow_right_injective₀ (a := (2 : ℚ)) (by decide) (by decide)
  apply Rat.cast_injective (α := K)
  rw [Rat.cast_zpow, Rat.cast_zpow]
  exact ht

section Action

variable (iota : (ι → ℤ) →+ Y) (t : Multiplicative Y →* Kˣ)

def torusMonomial :
    Multiplicative ((ι ⊕ ι) →₀ ℕ) →* MvPolynomial (ι ⊕ ι) K where
  toFun m := monomial m.toAdd (t (ofAdd (iota (difference m.toAdd))) : K)
  map_one' := by
    have hz : difference (0 : (ι ⊕ ι) →₀ ℕ) = 0 := by funext i; simp [difference]
    simp [hz]
  map_mul' := by
    intro m k
    simp only [toAdd_mul, difference_add, map_add, ofAdd_add, map_mul,
      Units.val_mul, monomial_mul_monomial]

/-- Diagonal action on the polynomial ring, before imposing any equations. -/
def polynomialPull : MvPolynomial (ι ⊕ ι) K →ₐ[K] MvPolynomial (ι ⊕ ι) K :=
  AddMonoidAlgebra.lift K _ _ (torusMonomial iota t)

theorem polynomialPull_monomial (m : (ι ⊕ ι) →₀ ℕ) (a : K) :
    polynomialPull iota t (monomial m a) =
      (t (ofAdd (iota (difference m))) : K) • monomial m a := by
  rw [polynomialPull, ← single_eq_monomial, AddMonoidAlgebra.lift_single, single_eq_monomial]
  change a • monomial m (t (ofAdd (iota (difference m))) : K) = _
  rw [smul_monomial, smul_monomial, smul_eq_mul, smul_eq_mul, mul_comm]

variable [Fintype ι]

theorem polynomialPull_hMap (f : MvPolynomial ι K) :
    polynomialPull iota t (hMap K f) = hMap K f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial m a => simp [polynomialPull_monomial]

variable (J : Ideal (MvPolynomial ι K))

/-- The extended ideal is stable because the action fixes every polynomial in h. -/
theorem polynomialPull_mem {p : MvPolynomial (ι ⊕ ι) K} (hp : p ∈ extendedIdeal J) :
    polynomialPull iota t p ∈ extendedIdeal J := by
  have h : extendedIdeal J ≤ (extendedIdeal J).comap (polynomialPull iota t).toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change polynomialPull iota t (hMap K f) ∈ extendedIdeal J
    rw [polynomialPull_hMap]
    exact Ideal.mem_map_of_mem (hMap K).toRingHom hf
  exact h hp

/-- The induced pullback on P / JP. -/
def torusPull (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y)
    (t : Multiplicative Y →* Kˣ) :
    (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) →ₐ[K]
      (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :=
  Ideal.Quotient.liftₐ (extendedIdeal J)
    ((Ideal.Quotient.mkₐ K (extendedIdeal J)).comp (polynomialPull iota t))
    (fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr (polynomialPull_mem iota t J hp))

theorem torusPull_mk (p : MvPolynomial (ι ⊕ ι) K) :
    torusPull J iota t (Ideal.Quotient.mk (extendedIdeal J) p) =
      Ideal.Quotient.mk (extendedIdeal J) (polynomialPull iota t p) := rfl

theorem torusPull_one (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :
    torusPull J iota 1 p = p := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [torusPull_mk]
  apply congrArg
  induction p using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, hf, hg]
  | monomial m a => simp [polynomialPull_monomial]

theorem torusPull_mul (u : Multiplicative Y →* Kˣ)
    (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :
    torusPull J iota (t * u) p = torusPull J iota t (torusPull J iota u p) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [torusPull_mk, torusPull_mk, torusPull_mk]
  apply congrArg
  induction p using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | monomial m a =>
    rw [polynomialPull_monomial, polynomialPull_monomial, map_smul, polynomialPull_monomial]
    rw [MonoidHom.mul_apply, Units.val_mul, mul_smul, smul_comm]


end Action

variable [Fintype ι] (J : Ideal (MvPolynomial ι K))
  (iota : (ι → ℤ) →+ Y) (ν : Y)

/-- Classes admitting a representative all of whose monomials have character ν. -/
def semiInvariant : Submodule K (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :=
  (restrictSupport K {m | iota (difference m) = ν}).map
    (Ideal.Quotient.mkₐ K (extendedIdeal J)).toLinearMap

theorem semiInvariant_eq_span :
    semiInvariant J iota ν = Submodule.span K
      ((fun m => Ideal.Quotient.mk (extendedIdeal J) (monomial m 1)) ''
        {m | iota (difference m) = ν}) := by
  rw [semiInvariant, restrictSupport_eq_span, Submodule.map_span, Set.image_image]
  rfl

theorem weightProjector_monomial (ℓ : ι → ℤ) (m : (ι ⊕ ι) →₀ ℕ) (a : K) :
    weightProjector J ℓ (Ideal.Quotient.mk (extendedIdeal J) (monomial m a)) =
      if difference m = ℓ then Ideal.Quotient.mk (extendedIdeal J) (monomial m a) else 0 := by
  change weightClass J ℓ (extractWeight K ℓ (monomial m a)) = _
  rw [extractWeight_monomial]
  split
  · next hm =>
    change Ideal.Quotient.mk (extendedIdeal J) (insertWeight K ℓ (monomial (commonExp m) a)) = _
    rw [insertWeight_monomial, recover_exponents hm]
  · exact map_zero _

/-- A representative has finite support, and the projections add up to its class. -/
theorem exists_weight_sum (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :
    ∃ s : Finset (ι → ℤ), ∑ ℓ ∈ s, weightProjector J ℓ p = p := by
  classical
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective p
  let s := f.support.image difference
  refine ⟨s, ?_⟩
  have hf := f.as_sum
  calc
    _ = ∑ ℓ ∈ s, ∑ m ∈ f.support, weightProjector J ℓ
        (Ideal.Quotient.mk (extendedIdeal J) (monomial m (f.coeff m))) := by
      apply Finset.sum_congr rfl
      intro ℓ _
      rw [← map_sum, ← map_sum, ← hf]
    _ = ∑ m ∈ f.support, Ideal.Quotient.mk (extendedIdeal J) (monomial m (f.coeff m)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.sum_eq_single_of_mem (difference m) (Finset.mem_image_of_mem _ hm)]
      · simp [weightProjector_monomial]
      · intro ℓ _ hℓ
        simp [weightProjector_monomial, Ne.symm hℓ]
    _ = _ := by rw [← map_sum, ← hf]

theorem weightProjector_mem {p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J}
    (hp : p ∈ semiInvariant J iota ν) {ℓ : ι → ℤ} (h : iota ℓ ≠ ν) :
    weightProjector J ℓ p = 0 := by
  rw [semiInvariant_eq_span] at hp
  induction hp using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨m, hm, rfl⟩ := hm
    have hn : difference m ≠ ℓ := by rintro rfl; exact h hm
    simp [weightProjector_monomial, hn]
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul _ _ _ ha => rw [map_smul, ha, smul_zero]

theorem weightProjector_mem_semiInvariant (ℓ : ι → ℤ)
    (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :
    weightProjector J ℓ p ∈ semiInvariant J iota (iota ℓ) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective p
  have h : weightProjector J ℓ (Ideal.Quotient.mk (extendedIdeal J) f) ∈
      reducedWeightSpace J ℓ := by
    rw [← range_weightClass]
    exact ⟨extractWeight K ℓ f, rfl⟩
  refine Submodule.map_mono (restrictSupport_mono K ?_) h
  intro m hm
  exact congrArg iota hm


/-- On the ℓ component, pullback multiplies by the evaluation at ι*ℓ. -/
theorem weightProjector_torusPull (ℓ : ι → ℤ) (t : Multiplicative Y →* Kˣ)
    (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :
    weightProjector J ℓ (torusPull J iota t p) =
      (t (ofAdd (iota ℓ)) : K) • weightProjector J ℓ p := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [torusPull_mk]
  let q := Ideal.Quotient.mkₐ K (extendedIdeal J)
  change weightProjector J ℓ (q (polynomialPull iota t f)) =
    (t (ofAdd (iota ℓ)) : K) • weightProjector J ℓ (q f)
  induction f using MvPolynomial.induction_on' with
  | add _ _ ha hb => simp only [map_add, ha, hb, smul_add]
  | monomial m a =>
    rw [polynomialPull_monomial, map_smul, map_smul]
    by_cases h : difference m = ℓ
    · rw [h]
    · have hz : weightProjector J ℓ (q (monomial m a)) = 0 := by
        simp [q, weightProjector_monomial, h]
      rw [hz, smul_zero, smul_zero]

/-- The quotient map is surjective on each character space. The forward
implication checks a representative. For the converse, separation of characters
forces each component with a different reducing weight to vanish. -/
theorem mem_semiInvariant_iff (hsep : SeparatesWeights K Y)
    (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J) :
    p ∈ semiInvariant J iota ν ↔
      ∀ t : Multiplicative Y →* Kˣ, torusPull J iota t p = (t (ofAdd ν) : K) • p := by
  constructor
  · intro hp t
    rw [semiInvariant_eq_span] at hp
    induction hp using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨m, hm, rfl⟩ := hm
      change iota (difference m) = ν at hm
      rw [torusPull_mk, polynomialPull_monomial, hm]
      exact map_smul (Ideal.Quotient.mkₐ K (extendedIdeal J)) _ _
    | zero => rw [map_zero, smul_zero]
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, smul_add]
    | smul c _ _ ha => rw [map_smul, ha, smul_comm c]
  · intro hp
    obtain ⟨s, hs⟩ := exists_weight_sum J p
    rw [← hs]
    apply Submodule.sum_mem
    intro ℓ _
    by_cases hz : weightProjector J ℓ p = 0
    · rw [hz]
      exact Submodule.zero_mem _
    have he : iota ℓ = ν := by
      apply hsep
      intro t
      exact smul_left_injective K hz ((weightProjector_torusPull J iota ℓ t p).symm.trans
        (by rw [hp, map_smul]))
    rw [← he]
    exact weightProjector_mem_semiInvariant J iota ℓ p

/-- Compatibility of multiplication with the character labels. -/
theorem semiInvariant_mul (hsep : SeparatesWeights K Y) {μ : Y}
    {p q : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J}
    (hp : p ∈ semiInvariant J iota ν) (hq : q ∈ semiInvariant J iota μ) :
    p * q ∈ semiInvariant J iota (ν + μ) := by
  apply (mem_semiInvariant_iff J iota _ hsep _).mpr
  intro t
  rw [map_mul, (mem_semiInvariant_iff J iota ν hsep p).mp hp t,
    (mem_semiInvariant_iff J iota μ hsep q).mp hq t,
    ofAdd_add, map_mul, Units.val_mul, smul_mul_assoc, mul_smul_comm, mul_smul]


/-- A torus eigenvector in the quotient has a polynomial lift on which the
torus already acts by the same character. -/
theorem semiInvariant_lift (hsep : SeparatesWeights K Y)
    (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J)
    (hp : ∀ t : Multiplicative Y →* Kˣ,
      torusPull J iota t p = (t (ofAdd ν) : K) • p) :
    ∃ f : MvPolynomial (ι ⊕ ι) K, Ideal.Quotient.mk (extendedIdeal J) f = p ∧
      ∀ t : Multiplicative Y →* Kˣ, polynomialPull iota t f = (t (ofAdd ν) : K) • f := by
  obtain ⟨f, hf, he⟩ := (mem_semiInvariant_iff J iota ν hsep p).mpr hp
  refine ⟨f, he, fun t => ?_⟩
  rw [restrictSupport_eq_span] at hf
  clear he
  induction hf using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨m, hm, rfl⟩ := hm
    change iota (difference m) = ν at hm
    rw [polynomialPull_monomial, hm]
  | zero => rw [map_zero, smul_zero]
  | add _ _ _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul c _ _ ha => rw [map_smul, ha, smul_comm c]

end Cutting.Hypertoric

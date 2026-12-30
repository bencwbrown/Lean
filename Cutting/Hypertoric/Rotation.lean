module

public import Cutting.Hypertoric.ChartMonomial
public import Cutting.Hypertoric.LinearQuotient
public import Cutting.Hypertoric.TorusCharacters

/-!
# Fibre rotation on the moment quotient (Part II, Proposition 5.1)

Pullback by (z,w) ↦ (z,cw) scales the moment equations by c. Its action
therefore descends to the quotient. It commutes with the reducing torus
and acts on a chart denominator by the power of c given by the slack.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial Multiplicative

variable {ι K ρ Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]

theorem rotationDegree_add (m k : (ι ⊕ ι) →₀ ℕ) :
    rotationDegree (m + k) = rotationDegree m + rotationDegree k := by
  simp [rotationDegree, Finset.sum_add_distrib]

theorem rotationDegree_diagonalExp (s : ι →₀ ℕ) :
    rotationDegree (diagonalExp s) = s.degree := by
  simp [rotationDegree, Finsupp.degree_eq_sum]

theorem rotationDegree_minimalExp (ℓ : ι → ℤ) :
    rotationDegree (minimalExp ℓ) = slack ℓ := rfl

def rotationMonomial (c : Kˣ) :
    Multiplicative ((ι ⊕ ι) →₀ ℕ) →* MvPolynomial (ι ⊕ ι) K where
  toFun m := monomial m.toAdd ((c : K) ^ rotationDegree m.toAdd)
  map_one' := by simp [rotationDegree]
  map_mul' := by
    intro m k
    rw [toAdd_mul, rotationDegree_add, pow_add, monomial_mul_monomial]

/-- Rotation on the polynomial ring before passing to the fibre. -/
def polynomialRotation (c : Kˣ) :
    MvPolynomial (ι ⊕ ι) K →ₐ[K] MvPolynomial (ι ⊕ ι) K :=
  AddMonoidAlgebra.lift K _ _ (rotationMonomial c)

theorem polynomialRotation_monomial (c : Kˣ) (m : (ι ⊕ ι) →₀ ℕ) (a : K) :
    polynomialRotation c (monomial m a) =
      ((c : K) ^ rotationDegree m) • monomial m a := by
  rw [polynomialRotation, ← single_eq_monomial, AddMonoidAlgebra.lift_single,
    single_eq_monomial]
  change a • monomial m ((c : K) ^ rotationDegree m) = _
  rw [smul_monomial, smul_monomial, smul_eq_mul, smul_eq_mul, mul_comm]

@[simp] theorem polynomialRotation_z (c : Kˣ) (i : ι) :
    polynomialRotation c (X (.inl i) : MvPolynomial (ι ⊕ ι) K) = X (.inl i) := by
  classical
  simp [X, polynomialRotation_monomial, rotationDegree]

@[simp] theorem polynomialRotation_w (c : Kˣ) (i : ι) :
    polynomialRotation c (X (.inr i) : MvPolynomial (ι ⊕ ι) K) = (c : K) • X (.inr i) := by
  classical
  simp [X, polynomialRotation_monomial, rotationDegree, Finsupp.single_apply]

theorem polynomialRotation_hMap (c : Kˣ) {n : ℕ} {f : MvPolynomial ι K}
    (hf : f.IsHomogeneous n) :
    polynomialRotation c (hMap K f) = ((c : K) ^ n) • hMap K f := by
  rw [f.as_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h : s.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hs)
  rw [hMap_monomial, polynomialRotation_monomial, rotationDegree_diagonalExp, h]

variable (g : ρ → ι →₀ K) (c : Kˣ)

/-- Rotation preserves the equations because they are linear in the products hᵢ. -/
theorem polynomialRotation_mem {p : MvPolynomial (ι ⊕ ι) K}
    (hp : p ∈ extendedIdeal (momentIdeal g)) :
    polynomialRotation c p ∈ extendedIdeal (momentIdeal g) := by
  have h : extendedIdeal (momentIdeal g) ≤
      (extendedIdeal (momentIdeal g)).comap (polynomialRotation c).toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change polynomialRotation c (hMap K (linearForm (g j))) ∈ extendedIdeal (momentIdeal g)
    rw [polynomialRotation_hMap c (linearForm_homogeneous _)]
    apply Submodule.smul_of_tower_mem
    exact Ideal.mem_map_of_mem (hMap K).toRingHom (Ideal.subset_span ⟨j, rfl⟩)
  exact h hp

/-- Pullback by rotation on the coordinate ring of the zero fibre. -/
def rotationPull :
    (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)) →ₐ[K]
      (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)) :=
  Ideal.Quotient.liftₐ (extendedIdeal (momentIdeal g))
    ((Ideal.Quotient.mkₐ K (extendedIdeal (momentIdeal g))).comp (polynomialRotation c))
    (fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr (polynomialRotation_mem g c hp))

theorem rotationPull_mk (p : MvPolynomial (ι ⊕ ι) K) :
    rotationPull g c (Ideal.Quotient.mk (extendedIdeal (momentIdeal g)) p) =
      Ideal.Quotient.mk (extendedIdeal (momentIdeal g)) (polynomialRotation c p) := rfl

theorem rotationPull_chartMonomial (ℓ : ι → ℤ) :
    rotationPull g c (chartMonomial (momentIdeal g) ℓ) =
      ((c : K) ^ slack ℓ) • chartMonomial (momentIdeal g) ℓ := by
  rw [chartMonomial, rotationPull_mk, polynomialRotation_monomial, rotationDegree_minimalExp]
  exact map_smul (Ideal.Quotient.mkₐ K (extendedIdeal (momentIdeal g))) _ _

/-- An extra degree in h contributes one extra unit of rotation degree. -/
theorem rotationPull_weightClass (ℓ : ι → ℤ) {n : ℕ} {f : MvPolynomial ι K}
    (hf : f.IsHomogeneous n) :
    rotationPull g c (weightClass (momentIdeal g) ℓ f) =
      ((c : K) ^ (slack ℓ + n)) • weightClass (momentIdeal g) ℓ f := by
  rw [weightClass_eq_chartMonomial_mul, map_mul, rotationPull_chartMonomial,
    rotationPull_mk, polynomialRotation_hMap c hf, pow_add]
  have h := map_smul (Ideal.Quotient.mkₐ K (extendedIdeal (momentIdeal g)))
    ((c : K) ^ n) (hMap K f)
  simp only [Ideal.Quotient.mkₐ_eq_mk] at h
  rw [h, smul_mul_assoc, mul_smul_comm, mul_smul]

theorem rotationPull_one (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)) :
    rotationPull g 1 p = p := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [rotationPull_mk]
  apply congrArg
  induction p using MvPolynomial.induction_on' with
  | add _ _ ha hb => rw [map_add, ha, hb]
  | monomial m a => simp [polynomialRotation_monomial]

theorem rotationPull_mul (d : Kˣ)
    (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)) :
    rotationPull g (c * d) p = rotationPull g c (rotationPull g d p) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [rotationPull_mk, rotationPull_mk, rotationPull_mk]
  apply congrArg
  induction p using MvPolynomial.induction_on' with
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | monomial m a =>
    rw [polynomialRotation_monomial, polynomialRotation_monomial, map_smul,
      polynomialRotation_monomial, Units.val_mul, mul_pow, mul_smul, smul_comm]

variable (iota : (ι → ℤ) →+ Y)

/-- Fibre rotation and torus pullback commute on the moment quotient. -/
theorem rotationPull_torusPull (t : Multiplicative Y →* Kˣ)
    (p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)) :
    rotationPull g c (torusPull (momentIdeal g) iota t p) =
      torusPull (momentIdeal g) iota t (rotationPull g c p) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [torusPull_mk, rotationPull_mk, rotationPull_mk, torusPull_mk]
  apply congrArg
  induction p using MvPolynomial.induction_on' with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | monomial m a =>
    rw [polynomialPull_monomial, polynomialRotation_monomial, map_smul, map_smul,
      polynomialPull_monomial, polynomialRotation_monomial, smul_comm]

/-- Every reducing character subspace is stable under fibre rotation. -/
theorem rotationPull_mem (ν : Y)
    {p : MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)}
    (hp : p ∈ semiInvariant (momentIdeal g) iota ν) :
    rotationPull g c p ∈ semiInvariant (momentIdeal g) iota ν := by
  rw [semiInvariant_eq_span] at hp ⊢
  induction hp using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨m, hm, rfl⟩ := hm
    rw [rotationPull_mk, polynomialRotation_monomial]
    change Ideal.Quotient.mkₐ K (extendedIdeal (momentIdeal g)) _ ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

end Cutting.Hypertoric

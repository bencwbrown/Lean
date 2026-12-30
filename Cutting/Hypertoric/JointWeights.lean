module

public import Cutting.Hypertoric.CutMonomials
public import Cutting.Hypertoric.ProductPullback

/-!
# The joint character on the product

We express the two eigenvalue equations uniformly on polynomials and
on regular functions. Cancelling a homogeneous denominator subtracts its
tensor degree. On polynomials these equations cut out the monomial span.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial Multiplicative

variable {K Y : Type*} [Field K] [AddCommGroup Y]

section Eigen

variable {R : Type*} [CommRing R] [Algebra K R]
  (f : (Multiplicative Y →* Kˣ) → R →+* R) (l : Kˣ → R →+* R) (ν : Y) (d n : ℕ)

def JointEigen (p : R) : Prop :=
  (∀ t, f t p = (t (ofAdd (n • ν)) : K) • p) ∧
  (∀ c, l c p = ((c : K) ^ (n*d)) • p)

variable {f l ν d n} {m : ℕ} {a b : R}

theorem JointEigen.mul (ha : JointEigen f l ν d m a) (hb : JointEigen f l ν d n b) :
    JointEigen f l ν d (m+n) (a*b) := by
  constructor
  · intro t
    rw [map_mul, ha.1, hb.1, add_smul, ofAdd_add, map_mul, Units.val_mul,
      smul_mul_assoc, mul_smul_comm, mul_smul]
  · intro c
    rw [map_mul, ha.2, hb.2, add_mul, pow_add, smul_mul_assoc, mul_smul_comm, mul_smul]

theorem JointEigen.cancel [IsDomain R] (ha : JointEigen f l ν d m a) (ha0 : a ≠ 0)
    (hab : JointEigen f l ν d (m+n) (a*b)) : JointEigen f l ν d n b := by
  constructor
  · intro t
    have h := hab.1 t
    rw [map_mul, ha.1, add_smul, ofAdd_add, map_mul, Units.val_mul,
      smul_mul_assoc, mul_smul] at h
    apply mul_left_cancel₀ ha0
    rw [mul_smul_comm]
    exact (smul_right_injective R (t (ofAdd (m • ν))).ne_zero) h
  · intro c
    have h := hab.2 c
    rw [map_mul, ha.2, add_mul, pow_add, smul_mul_assoc, mul_smul] at h
    apply mul_left_cancel₀ ha0
    rw [mul_smul_comm]
    exact (smul_right_injective R (pow_ne_zero (m*d) c.ne_zero)) h

theorem jointEigen_map_iff {S : Type*} [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (hinj : Function.Injective φ)
    {f' : (Multiplicative Y →* Kˣ) → S →+* S} {l' : Kˣ → S →+* S}
    (hf : ∀ t p, f' t (φ p) = φ (f t p)) (hl : ∀ c p, l' c (φ p) = φ (l c p)) (p : R) :
    JointEigen f' l' ν d n (φ p) ↔ JointEigen f l ν d n p := by
  simp only [JointEigen, hf, hl, ← map_smul φ, hinj.eq_iff]

end Eigen

variable {ι ρ : Type*} [Fintype ι]
  (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d n : ℕ)

local notation "J" => momentIdeal g
local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)
local notation "W" => jointSpace (momentIdeal g) iota lam d
local notation "rot" => fun c => AlgHom.toLinearMap (rotationPull g c)

def reducingLine (t : Multiplicative Y →* Kˣ) : (Q)[X] →+* (Q)[X] :=
  linePull (torusPull J iota t).toRingHom (algebraMap K Q 1)

def diagonalLine (c : Kˣ) : (Q)[X] →+* (Q)[X] :=
  linePull (rotationPull g c).toRingHom (algebraMap K Q c)

variable [CharZero K]

theorem mem_jointSpace_coeff (p : (Q)[X]) :
    p ∈ W n ↔ ∀ j : ℕ, p.coeff j ∈ rotationSpace
      (semiInvariant J iota (n • iota lam)) (rot) (((n*d : ℕ) : ℤ) - j) := by
  constructor
  · intro hp j
    rw [jointSpace] at hp
    induction hp using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨a, ha, rfl⟩ := hm
      change CutGrade iota lam d n a at ha
      rw [cutMono, coeff_monomial_apply]
      split
      · next hj =>
        rw [rotationSpace_eq_span]
        exact Submodule.subset_span ⟨_, ⟨ha.1, by have := ha.2; omega⟩, rfl⟩
      · exact Submodule.zero_mem _
    | zero => rw [coeff_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [coeff_add]; exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => rw [AddMonoidAlgebra.coeff_smul_apply]; exact Submodule.smul_mem _ c ha
  · intro hp
    rw [p.as_sum_support]
    apply Submodule.sum_mem
    intro j _
    have hj := hp j
    rw [rotationSpace_eq_span] at hj
    generalize p.coeff j = q at hj ⊢
    induction hj using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨a, ha, rfl⟩ := hm
      change iota (difference a) = _ ∧ (rotationDegree a : ℤ) = _ at ha
      refine Submodule.subset_span ⟨withY j a, ?_, ?_⟩
      · change CutGrade iota lam d n _
        rw [CutGrade, baseExp_withY]
        exact ⟨ha.1, by change rotationDegree a + j = n*d; omega⟩
      · rw [cutMono, baseExp_withY]; rfl
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => rw [← smul_monomial]; exact Submodule.smul_mem _ c ha

omit [CharZero K] in
private theorem coeff_cut_iff (c : Kˣ) (j : ℕ) (a x : Q) :
    (c : K)^j • a = (c : K)^(n*d) • x ↔ a = (c : K)^(((n*d : ℕ) : ℤ) - j) • x := by
  rw [zpow_sub₀ c.ne_zero, zpow_natCast, zpow_natCast, div_eq_inv_mul, mul_smul,
    eq_inv_smul_iff₀ (pow_ne_zero _ c.ne_zero)]

theorem mem_jointSpace_iff (hsep : SeparatesWeights K Y) (p : (Q)[X]) :
    p ∈ W n ↔ JointEigen (reducingLine g iota) (diagonalLine g) (iota lam) d n p := by
  rw [mem_jointSpace_coeff]
  simp only [mem_rotationSpace_iff, mem_semiInvariant_iff J iota _ hsep,
    AlgHom.toLinearMap_apply]
  constructor
  · intro hp
    constructor
    · intro t
      ext j
      rw [reducingLine, linePull_coeff_smul, one_pow, one_smul,
        AddMonoidAlgebra.coeff_smul_apply, (hp j).1]
    · intro c
      ext j
      rw [diagonalLine, linePull_coeff_smul, AddMonoidAlgebra.coeff_smul_apply,
        coeff_cut_iff]
      exact (hp j).2 c
  · intro hp j
    constructor
    · intro t
      have h := congrArg (fun q : (Q)[X] => q.coeff j) (hp.1 t)
      rwa [reducingLine, linePull_coeff_smul, one_pow, one_smul,
        AddMonoidAlgebra.coeff_smul_apply] at h
    · intro c
      have h := congrArg (fun q : (Q)[X] => q.coeff j) (hp.2 c)
      rwa [diagonalLine, linePull_coeff_smul, AddMonoidAlgebra.coeff_smul_apply,
        coeff_cut_iff] at h

end Cutting.Hypertoric

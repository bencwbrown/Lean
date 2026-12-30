module

public import Cutting.Degeneration.Graded
public import Cutting.Hypertoric.Rotation
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The reducing group and cutting character on the pair quotient

The character group of the kernel of the torus map with pullback L is the
cokernel of L. We keep the whole cokernel, including any torsion. In the
group algebra the reducing and cutting characters are independent of
the availability of points over the base ring.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric MvPolynomial AddMonoidAlgebra Multiplicative

variable {ι M R : Type} [AddCommGroup M] [CommRing R] {n : ℕ}
  (F : ι → Coeff R n) (L : M →+ (ι → ℤ))

/-- Characters of the reducing group times the cutting multiplicative group. -/
abbrev cuttingCharacters := ((ι → ℤ) ⧸ L.range) × ℤ

/-- The character on a monomial of given difference and cutting degree. -/
def cuttingWeight (β : ι → ℤ) (D : ℕ) : cuttingCharacters L :=
  (QuotientAddGroup.mk' L.range β, D)

namespace PairWeights

section Polynomial

variable {A B Γ σ : Type} [CommRing A] [CommRing B] [AddCommGroup Γ]
  (φ : MvPolynomial σ A →+* B) (w : (σ →₀ ℕ) →+ Γ)
  (f : A →+* AddMonoidAlgebra B Γ)

def weightedMonomial : Multiplicative (σ →₀ ℕ) →* AddMonoidAlgebra B Γ where
  toFun m := single (w m.toAdd) (φ (monomial m.toAdd 1))
  map_one' := by simp; rfl
  map_mul' := by
    intro m k
    rw [toAdd_mul, map_add, single_mul_single, ← map_mul, monomial_mul_monomial, mul_one]

def weightedEval : MvPolynomial σ A →+* AddMonoidAlgebra B Γ :=
  liftNCRingHom f (weightedMonomial φ w) (fun _ _ => Commute.all _ _)

private theorem weightedEval_monomial (m : σ →₀ ℕ) (a : A) :
    weightedEval φ w f (monomial m a) = f a * single (w m) (φ (monomial m 1)) := by
  rw [weightedEval, ← single_eq_monomial, liftNCRingHom_single]
  rfl

end Polynomial

def coeffWeight : (Fin (n+1) →₀ ℕ) →+ cuttingCharacters L where
  toFun k := (0, k.degree)
  map_zero' := by simp
  map_add' := by intros; simp [Prod.mk_add_mk]

def coeffEval : Coeff R n →+* AddMonoidAlgebra (PairRing F) (cuttingCharacters L) :=
  weightedEval ((Ideal.Quotient.mk (relations F)).comp C) (coeffWeight L)
    (singleZeroRingHom.comp (algebraMap R (PairRing F)))

private theorem coeffEval_monomial (k : Fin (n+1) →₀ ℕ) (a : R) :
    coeffEval F L (monomial k a) =
      single (0, (k.degree : ℤ)) (Ideal.Quotient.mk (relations F) (C (monomial k a))) := by
  rw [coeffEval, weightedEval_monomial]
  change single 0 (Ideal.Quotient.mk (relations F) (C (C a))) *
    single (0, (k.degree : ℤ)) (Ideal.Quotient.mk (relations F) (C (monomial k 1))) = _
  rw [single_mul_single, zero_add, ← map_mul, ← map_mul, C_mul_monomial, mul_one]

private theorem coeffEval_homogeneous (p : Coeff R n) (D : ℕ) (h : p.IsHomogeneous D) :
    coeffEval F L p = single (0, (D : ℤ)) (Ideal.Quotient.mk (relations F) (C p)) := by
  change _ = singleAddHom _ (Ideal.Quotient.mk (relations F) (C p))
  rw [p.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he : k.degree = D := by
    by_contra hne
    exact (mem_support_iff.mp hk) (h.coeff_eq_zero hne)
  rw [coeffEval_monomial, he]
  rfl

variable [Fintype ι]

def pairWeight : ((ι ⊕ ι) →₀ ℕ) →+ cuttingCharacters L where
  toFun m := cuttingWeight L (difference m) (rotationDegree m)
  map_zero' := by
    have h : difference (0 : (ι ⊕ ι) →₀ ℕ) = 0 := by ext; simp [difference]
    simp [cuttingWeight, h, rotationDegree]
  map_add' := by
    intro m k
    simp [cuttingWeight, difference_add, rotationDegree_add, Prod.mk_add_mk]

def pairEval : MvPolynomial (ι ⊕ ι) (Coeff R n) →+*
    AddMonoidAlgebra (PairRing F) (cuttingCharacters L) :=
  weightedEval (Ideal.Quotient.mk (relations F)) (pairWeight L) (coeffEval F L)

private theorem pairEval_monomial (m : (ι ⊕ ι) →₀ ℕ) (a : Coeff R n)
    (D : ℕ) (h : a.IsHomogeneous D) :
    pairEval F L (monomial m a) =
      single (cuttingWeight L (difference m) (rotationDegree m + D))
        (Ideal.Quotient.mk (relations F) (monomial m a)) := by
  rw [pairEval, weightedEval_monomial, coeffEval_homogeneous F L a D h, single_mul_single,
    ← map_mul, C_mul_monomial, mul_one]
  simp [pairWeight, cuttingWeight, Prod.mk_add_mk, add_comm (D : ℤ)]

variable (hF : ∀ i, (F i).IsHomogeneous 1)

include hF in
private theorem pairEval_relation (i : ι) :
    pairEval F L (X (.inl i) * X (.inr i)) = pairEval F L (C (F i)) := by
  classical
  have he : diagonalExp (Finsupp.single i 1) =
      Finsupp.single (.inl i) 1 + Finsupp.single (.inr i) 1 := by
    ext (j | j) <;> simp [Finsupp.single_apply]
  have hp : (X (.inl i) * X (.inr i) : MvPolynomial (ι ⊕ ι) (Coeff R n)) =
      monomial (diagonalExp (Finsupp.single i 1)) 1 := by
    rw [X, X, monomial_mul_monomial, he, one_mul]
  have hd : difference (0 : (ι ⊕ ι) →₀ ℕ) = 0 := by ext; simp [difference]
  have hq := mk_pair F i
  rw [hp] at hq
  have hl := pairEval_monomial F L (diagonalExp (Finsupp.single i 1)) 1 0
    (isHomogeneous_one _ _)
  have hr := pairEval_monomial F L 0 (F i) 1 (hF i)
  rw [hq, difference_diagonalExp, rotationDegree_diagonalExp, Finsupp.degree_single,
    add_zero] at hl
  rw [hd, monomial_zero', show rotationDegree (0 : (ι ⊕ ι) →₀ ℕ) = 0 by simp [rotationDegree],
    zero_add] at hr
  exact (congrArg (pairEval F L) hp).trans (hl.trans hr.symm)

omit [Fintype ι] in
private theorem ker_of_eq {A B Γ : Type} [CommRing A] [CommRing B] [AddCommGroup Γ]
    (f : A →+* AddMonoidAlgebra B Γ)
    (x y : ι → A) (he : ∀ i, f (x i) = f (y i))
    (z : A) (hz : z ∈ Ideal.span (Set.range fun i => x i - y i)) : f z = 0 := by
  have h : Ideal.span (Set.range fun i => x i - y i) ≤ f.ker := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr ((map_sub f _ _).trans (sub_eq_zero.mpr (he i)))
  exact h hz

include hF in
theorem pairEval_ker (x : MvPolynomial (ι ⊕ ι) (Coeff R n))
    (hx : x ∈ relations F) : pairEval F L x = 0 := by
  refine ker_of_eq (ι := ι) (A := MvPolynomial (ι ⊕ ι) (Coeff R n)) (B := PairRing F)
    (Γ := cuttingCharacters L) (pairEval F L) (fun i => X (.inl i) * X (.inr i))
    (fun i => C (F i)) ?_ x ?_
  · exact pairEval_relation F L hF
  · exact hx

end PairWeights

open PairWeights

variable [Fintype ι] (hF : ∀ i, (F i).IsHomogeneous 1)

/-- The diagonal coaction, with the group algebra written over the pair ring.
Each matched pair has weight (0,1), as does its defining linear form. -/
def pairCoaction : PairRing F →ₐ[R] AddMonoidAlgebra (PairRing F) (cuttingCharacters L) where
  toRingHom := Ideal.Quotient.lift (relations F) (pairEval F L) (pairEval_ker F L hF)
  commutes' a := by
    change pairEval F L (monomial 0 (monomial 0 a)) = single 0
      (Ideal.Quotient.mk (relations F) (monomial 0 (monomial 0 a)))
    rw [pairEval_monomial F L _ _ _ (isHomogeneous_monomial a rfl)]
    have hd : difference (0 : (ι ⊕ ι) →₀ ℕ) = 0 := by ext; simp [difference]
    simp [hd, rotationDegree, cuttingWeight]
    rfl

theorem pairCoaction_raw (m : (ι ⊕ ι) →₀ ℕ) (k : Fin (n+1) →₀ ℕ) :
    pairCoaction F L hF (raw F m k) =
      single (cuttingWeight L (difference m) (rotationDegree m + k.degree)) (raw F m k) :=
  pairEval_monomial F L _ _ _ (isHomogeneous_monomial (1 : R) rfl)

omit [Fintype ι] in
/-- Scalar multiples of the raw monomials generate the quotient additively. -/
theorem pair_raw_induction {P : PairRing F → Prop} (v : PairRing F)
    (add : ∀ u v, P u → P v → P (u+v))
    (term : ∀ m k (a : R), P (a • raw F m k)) : P v := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add _ _ hp hq
  | monomial m b =>
    induction b using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact add _ _ hp hq
    | monomial k a =>
      have e : a • raw F m k =
          Ideal.Quotient.mk (relations F) (monomial m (monomial k a)) := by
        refine (Algebra.smul_def a (raw F m k)).trans ?_
        change Ideal.Quotient.mk (relations F) (C (C a)) *
          Ideal.Quotient.mk _ (monomial m (monomial k (1 : R))) = _
        rw [← map_mul, C_mul_monomial, C_mul_monomial, mul_one]
      rw [← e]
      exact term m k a

namespace PairWeights

variable (A Γ : Type) [CommRing A] [AddCommGroup Γ]

/-- Evaluate the group algebra at the identity. -/
def counit : AddMonoidAlgebra A Γ →+* A :=
  liftNCRingHom (RingHom.id A) 1 (fun _ _ => Commute.all _ _)

theorem counit_single (χ : Γ) (a : A) : counit A Γ (single χ a) = a := by
  rw [counit, liftNCRingHom_single]
  exact mul_one _

def diagonalMonomial : Multiplicative Γ →*
    AddMonoidAlgebra (AddMonoidAlgebra A Γ) Γ where
  toFun χ := single χ.toAdd (single χ.toAdd 1)
  map_one' := rfl
  map_mul' := by
    intro χ ψ
    rw [toAdd_mul, single_mul_single, single_mul_single, mul_one]

/-- Pull a character back along multiplication in the diagonalizable group. -/
def comult : AddMonoidAlgebra A Γ →+* AddMonoidAlgebra (AddMonoidAlgebra A Γ) Γ :=
  liftNCRingHom (singleZeroRingHom.comp singleZeroRingHom) (diagonalMonomial A Γ)
    (fun _ _ => Commute.all _ _)

theorem comult_single (χ : Γ) (a : A) :
    comult A Γ (single χ a) = single χ (single χ a) := by
  rw [comult, liftNCRingHom_single]
  change single 0 (single 0 a) * single χ (single χ 1) = _
  rw [single_mul_single, single_mul_single, zero_add, mul_one]

end PairWeights

theorem pairCoaction_counit (v : PairRing F) :
    counit _ _ (pairCoaction F L hF v) = v := by
  induction v using pair_raw_induction F with
  | add _ _ hu hv => rw [map_add, map_add, hu, hv]
  | term e k a => rw [map_smul, pairCoaction_raw, smul_single, counit_single]

theorem pairCoaction_coassoc (v : PairRing F) :
    mapRingHom _ (pairCoaction F L hF).toRingHom (pairCoaction F L hF v) =
      comult _ _ (pairCoaction F L hF v) := by
  induction v using pair_raw_induction F with
  | add _ _ hu hv => rw [map_add, map_add, map_add, hu, hv]
  | term e k a =>
    rw [map_smul, pairCoaction_raw, smul_single, mapRingHom_single, comult_single]
    exact congrArg (single _) ((map_smul (pairCoaction F L hF) a _).trans (by
      rw [pairCoaction_raw, smul_single]))

/-- The same weight formula works after any change of coefficients. -/
theorem pairCoaction_change {S : Type} [CommRing S] {G : ι → Coeff S n}
    (hG : ∀ i, (G i).IsHomogeneous 1) (f : R →+* S)
    (hf : ∀ i, MvPolynomial.map f (F i) = G i) (v : PairRing F) :
    mapRingHom _ (pairMap (MvPolynomial.map f) hf) (pairCoaction F L hF v) =
      pairCoaction G L hG (pairMap (MvPolynomial.map f) hf v) := by
  induction v using pair_raw_induction F with
  | add _ _ hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | term m k a =>
    have h : pairMap (MvPolynomial.map f) hf (a • raw F m k) = f a • raw G m k := by
      refine (congrArg (pairMap (MvPolynomial.map f) hf)
        (Algebra.smul_def a (raw F m k))).trans ?_
      refine Eq.trans ?_ (Algebra.smul_def (f a) (raw G m k)).symm
      rw [map_mul]
      change pairMap _ _ (Ideal.Quotient.mk _ (C (C a))) * pairMap _ _ (raw F m k) =
        Ideal.Quotient.mk _ (C (C (f a))) * raw G m k
      simp only [raw, pairMap_mk, map_C, map_monomial, map_one]
    rw [map_smul, pairCoaction_raw, smul_single, mapRingHom_single, h, map_smul,
      pairCoaction_raw, smul_single]

end Cutting.Degeneration

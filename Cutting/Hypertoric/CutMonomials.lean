module

public import Cutting.Hypertoric.RotationFiltration

/-!
# Monomials for the joint character

On the affine moment fibre times the auxiliary line, a monomial has a
K-character and a total cutting weight. The additional exponent counts y.
The grading here uses all multiples of the pair (ν,d).
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial

abbrev CutExponent (ι : Type*) := Option (ι ⊕ ι) → ℕ

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]

def baseExp (e : CutExponent ι) : (ι ⊕ ι) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => e (some i))

def withY (j : ℕ) (a : (ι ⊕ ι) →₀ ℕ) : CutExponent ι
  | none => j
  | some i => a i

@[simp] theorem baseExp_withY (j : ℕ) (a : (ι ⊕ ι) →₀ ℕ) :
    baseExp (withY j a) = a := by ext; rfl

@[simp] theorem baseExp_zero : baseExp (0 : CutExponent ι) = 0 := by ext; rfl

theorem baseExp_add (e f : CutExponent ι) : baseExp (e + f) = baseExp e + baseExp f := by
  ext
  rfl

variable (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d : ℕ)

def CutGrade (n : ℕ) (e : CutExponent ι) : Prop :=
  iota (difference (baseExp e)) = n • iota lam ∧
    rotationDegree (baseExp e) + e none = n * d

theorem cutGrade_zero : CutGrade iota lam d 0 0 := by
  have h : difference (0 : (ι ⊕ ι) →₀ ℕ) = 0 := by ext; simp [difference]
  simp [CutGrade, h, rotationDegree]

variable {iota lam d}

theorem CutGrade.add {m n : ℕ} {a b : CutExponent ι}
    (ha : CutGrade iota lam d m a) (hb : CutGrade iota lam d n b) :
    CutGrade iota lam d (m+n) (a+b) := by
  rw [CutGrade, baseExp_add, difference_add, map_add, rotationDegree_add,
    Pi.add_apply, ha.1, hb.1, add_smul, add_mul, ← ha.2, ← hb.2]
  exact ⟨rfl, by ac_rfl⟩

theorem CutGrade.sub {m n : ℕ} {a b : CutExponent ι}
    (ha : CutGrade iota lam d m a) (hb : CutGrade iota lam d n b)
    (hmn : m < n) (hab : a ≤ b) : CutGrade iota lam d (n-m) (b-a) := by
  have h := hb
  have he : b - a + a = b := funext fun i => Nat.sub_add_cancel (hab i)
  rw [← he, CutGrade, baseExp_add, difference_add, map_add,
    rotationDegree_add, Pi.add_apply, ← tsub_add_cancel_of_le hmn.le,
    add_smul, add_mul, ← ha.1, ← ha.2] at h
  exact ⟨add_right_cancel h.1, by have := h.2; omega⟩

theorem CutGrade.smul {m : ℕ} {a : CutExponent ι}
    (ha : CutGrade iota lam d m a) (k : ℕ) : CutGrade iota lam d (k*m) (k • a) := by
  induction k with
  | zero => simpa using cutGrade_zero iota lam d
  | succ k ih =>
    rw [succ_nsmul, Nat.succ_mul]
    exact ih.add ha

variable (J : Ideal (MvPolynomial ι K))

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J

def cutMono (e : CutExponent ι) : (Q)[X] :=
  monomial (e none)
    (Ideal.Quotient.mk (extendedIdeal J) (MvPolynomial.monomial (baseExp e) 1))

@[simp] theorem cutMono_zero : cutMono J 0 = 1 := by
  simp [cutMono, MvPolynomial.monomial_zero', monomial_zero_left]

theorem cutMono_add (e f : CutExponent ι) :
    cutMono J (e+f) = cutMono J e * cutMono J f := by
  rw [cutMono, cutMono, cutMono, baseExp_add, Pi.add_apply, monomial_mul_monomial,
    ← map_mul, MvPolynomial.monomial_mul_monomial, one_mul]

theorem cutMono_smul (k : ℕ) (e : CutExponent ι) : cutMono J (k • e) = cutMono J e ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, cutMono_add, ih, pow_succ]

theorem cutMono_dvd {a b : CutExponent ι} (h : a ≤ b) : cutMono J a ∣ cutMono J b :=
  ⟨cutMono J (b-a), by
    have he : a + (b-a) = b := funext fun i => Nat.add_sub_of_le (h i)
    rw [← cutMono_add, he]⟩

/-- The span in the actual quotient ring, in tensor degree n. -/
def jointSpace (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)
    (d n : ℕ) : Submodule K (MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J)[X] :=
  Submodule.span K (cutMono J '' {e | CutGrade iota lam d n e})

end Cutting.Hypertoric

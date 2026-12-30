module

public import Cutting.Degeneration.CutWeights

/-!
# Integer exponents on the metric coordinates

Balance for exponents means exactly a permitted residual label
and the prescribed total cutting degree.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

def pairPowers (v : Option (Position ι n) → ℕ) : (ι ⊕ ι) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => v (some (.inl i))

@[simp] theorem pairPowers_apply (v : Option (Position ι n) → ℕ) (i : ι ⊕ ι) :
    pairPowers v i = v (some (.inl i)) := rfl

variable {M : Type} [AddCommGroup M] {P : ι → ι → ℤ} {D : M →+ (ι → ℤ)} {lam : ι → ℤ}
  {E : Set (ι → ℝ)} {K : Subgroup (ι → Circle)}

theorem CutWeights.neutral (hw : CutWeights P D lam E K) (d : ℕ)
    (v : Option (Position ι n) → ℕ) :
    Neutral (rows n P lam d) v ↔ ∃ a, difference (pairPowers v) = labelWeight D lam (v none) a ∧
      rotationDegree (pairPowers v) + (∑ j : Option (Fin n), v (some (.inr j))) = v none * d := by
  have h0 : (∑ i, rows n P lam d none i * (v i : ℤ) = 0) ↔
      rotationDegree (pairPowers v) + (∑ j : Option (Fin n), v (some (.inr j))) = v none * d := by
    rw [← Int.ofNat_inj]
    simp only [Fintype.sum_option,Fintype.sum_sum_type,rows,rotationDegree,pairPowers_apply,
      zero_mul,one_mul,Finset.sum_const_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
    constructor <;> intro h <;> linarith
  have hj (j : ι) : (∑ i, rows n P lam d (some j) i * (v i : ℤ) = 0) ↔
      ∑ i, P j i * ((difference (pairPowers v) - (v none : ℤ) • lam) i) = 0 := by
    simp only [Fintype.sum_option,Fintype.sum_sum_type,rows,difference,pairPowers_apply,
      zero_mul,Finset.sum_const_zero,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      mul_sub, neg_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
    simp_rw [show ∀ i, P j i * ((v none : ℤ) * lam i) = P j i * lam i * v none by intro; ring]
    constructor <;> intro h <;> linarith
  constructor
  · intro hv
    obtain ⟨a,ha⟩ := (hw.integral _).mp fun j => (hj j).mp (hv (some j))
    exact ⟨a,sub_eq_iff_eq_add'.mp ha,h0.mp (hv none)⟩
  rintro ⟨a,ha,hd⟩ (_|j)
  · exact h0.mpr hd
  exact (hj j).mpr ((hw.integral _).mpr ⟨a,sub_eq_iff_eq_add'.mpr ha⟩ j)

end Cutting.Degeneration.Transport

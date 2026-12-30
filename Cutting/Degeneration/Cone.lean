module

public import Cutting.Hypertoric.WeightSpace

/-!
# Integral labels in the cone over the cut polytope

The retained coordinates are the exponents of the auxiliary variable and the
transverse moment variables. The exponent of the axial variable is determined
by the budget. Matched pairs in a product contribute their full degree to that
exponent. We test membership in the ambient group, so saturation also tests
labels that do not initially have nonnegative coordinates.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric

variable {ι M : Type} [Fintype ι] [AddCommGroup M] {n : ℕ}

/-- Matched pairs account for exactly the drop in slack upon multiplication. -/
theorem slack_carry (β γ : ι → ℤ) :
    slack (β + γ) + (commonExp (minimalExp β + minimalExp γ)).degree =
      slack β + slack γ := by
  have hd : difference (minimalExp β + minimalExp γ) = β + γ := by
    rw [difference_add, difference_minimalExp, difference_minimalExp]
  rw [← rotationDegree_normal, recover_exponents hd, rotationDegree, slack, slack,
    ← Finset.sum_add_distrib]
  rfl

/-- Each choice of a subset gives a linear lower bound for the slack. -/
theorem neg_sum_le_slack (β : ι → ℤ) (I : Finset ι) :
    -(∑ i ∈ I, β i) ≤ (slack β : ℤ) := by
  rw [slack, Nat.cast_sum, ← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ i ∈ I, ((-β i).toNat : ℤ) := Finset.sum_le_sum fun i _ => by omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg I.subset_univ fun _ _ _ => by omega

/-- Taking precisely the negative entries attains the bound. -/
theorem slack_eq_neg_sum (β : ι → ℤ) :
    (slack β : ℤ) = -(∑ i ∈ Finset.univ.filter (fun i => β i < 0), β i) := by
  rw [slack, Nat.cast_sum, Finset.sum_filter, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> omega

/-- Tensor degree, residual weight, and the retained exponents in that order. -/
abbrev Label (M : Type) (n : ℕ) := ℤ × M × (Fin n → ℤ)

/-- The exponent difference in tensor degree m and residual weight x. -/
def labelWeight (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (m : ℤ) (x : M) : ι → ℤ :=
  m • lam + L x

omit [Fintype ι] in
theorem labelWeight_add (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (m p : ℤ) (x y : M) :
    labelWeight L lam (m + p) (x + y) =
      labelWeight L lam m x + labelWeight L lam p y := by
  rw [labelWeight, labelWeight, labelWeight, add_smul, map_add, add_add_add_comm]

/-- Nonnegativity of this homomorphism is one homogeneous cut inequality. -/
def labelHalfspace (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℤ) (I : Finset ι) :
    Label M n →+ ℤ where
  toFun p := p.1 * d + (∑ i ∈ I, labelWeight L lam p.1 p.2.1 i) - ∑ j, p.2.2 j
  map_zero' := by simp [labelWeight]
  map_add' := by
    rintro ⟨m, x, k⟩ ⟨p, y, l⟩
    change (m + p) * d + (∑ i ∈ I, labelWeight L lam (m + p) (x + y) i) -
      ∑ j, (k + l) j = _
    rw [labelWeight_add, add_mul]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    omega

/-- The integral points of the label cone, presented as an intersection of
homogeneous half-spaces. Addition here is the ambient coordinatewise addition. -/
def labelCone (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℤ) (n : ℕ) :
    AddSubmonoid (Label M n) where
  carrier := {p | 0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2.2 j) ∧ ∀ I, 0 ≤ labelHalfspace L lam d I p}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    refine ⟨add_nonneg hp.1 hq.1, fun j => add_nonneg (hp.2.1 j) (hq.2.1 j), ?_⟩
    intro I
    rw [map_add]
    exact add_nonneg (hp.2.2 I) (hq.2.2 I)

variable (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℤ)

omit [Fintype ι] in
theorem mem_labelCone_halfspaces (p : Label M n) :
    p ∈ labelCone L lam d n ↔
      0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2.2 j) ∧ ∀ I, 0 ≤ labelHalfspace L lam d I p := Iff.rfl

/-- The single slack budget is equivalent to all the subset inequalities. -/
theorem mem_labelCone (p : Label M n) :
    p ∈ labelCone L lam d n ↔ 0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2.2 j) ∧
      (slack (labelWeight L lam p.1 p.2.1) : ℤ) + ∑ j, p.2.2 j ≤ p.1 * d := by
  rw [mem_labelCone_halfspaces]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  let β := labelWeight L lam p.1 p.2.1
  change (∀ I : Finset ι, 0 ≤ p.1 * d + (∑ i ∈ I, β i) - ∑ j, p.2.2 j) ↔
    (slack β : ℤ) + ∑ j, p.2.2 j ≤ p.1 * d
  constructor
  · intro h
    rw [slack_eq_neg_sum]
    specialize h (Finset.univ.filter fun i => β i < 0)
    omega
  · intro h I
    have hi := neg_sum_le_slack β I
    omega

/-- On lattice points the same inequalities use the real slack of Part I. -/
theorem mem_labelCone_real (p : Label M n) :
    p ∈ labelCone L lam d n ↔
      0 ≤ (p.1 : ℝ) ∧ (∀ j, 0 ≤ (p.2.2 j : ℝ)) ∧
        realSlack (fun i => (labelWeight L lam p.1 p.2.1 i : ℝ)) +
          ∑ j, (p.2.2 j : ℝ) ≤ (p.1 : ℝ) * d := by
  rw [mem_labelCone, ← cast_slack]
  norm_cast

omit [Fintype ι] in
/-- Saturation holds in the whole ambient group, including negative degrees. -/
theorem labelCone_saturated (p : Label M n) {r : ℕ} (hr : 0 < r)
    (h : r • p ∈ labelCone L lam d n) : p ∈ labelCone L lam d n := by
  have cancel (a : ℤ) (ha : 0 ≤ r • a) : 0 ≤ a :=
    (nsmul_le_nsmul_iff_right hr.ne').mp (by simpa only [smul_zero] using ha)
  rw [mem_labelCone_halfspaces] at h ⊢
  refine ⟨cancel _ h.1, fun j => cancel _ (h.2.1 j), fun I => cancel _ ?_⟩
  rw [← map_nsmul]
  exact h.2.2 I

omit [Fintype ι] in
theorem nsmul_mem_labelCone_iff (p : Label M n) {r : ℕ} (hr : 0 < r) :
    r • p ∈ labelCone L lam d n ↔ p ∈ labelCone L lam d n :=
  ⟨labelCone_saturated L lam d p hr, fun h => (labelCone L lam d n).nsmul_mem h r⟩

/-- Embed the nonnegative tensor degree and exponents into the ambient group. -/
def natLabel (m : ℕ) (x : M) (k : Fin n → ℕ) : Label M n :=
  (m, x, fun j => (k j : ℤ))

theorem natLabel_add (m p : ℕ) (x y : M) (k l : Fin n → ℕ) :
    natLabel (m + p) (x + y) (k + l) = natLabel m x k + natLabel p y l := by
  simp [natLabel, Prod.mk_add_mk, Pi.add_def]

theorem natLabel_mem_labelCone (d m : ℕ) (x : M) (k : Fin n → ℕ) :
    natLabel m x k ∈ labelCone L lam d n ↔
      slack (labelWeight L lam m x) + ∑ j, k j ≤ m * d := by
  rw [mem_labelCone]
  change (0 ≤ (m : ℤ) ∧ (∀ j, 0 ≤ (k j : ℤ)) ∧
    (slack (labelWeight L lam m x) : ℤ) + ∑ j, (k j : ℤ) ≤ (m : ℤ) * d) ↔ _
  rw [and_iff_right (Int.natCast_nonneg m),
    and_iff_right (fun j => Int.natCast_nonneg (k j)),
    ← Nat.cast_sum, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]

/-- Every lattice point in the cone comes from natural tensor and exponent data. -/
theorem natLabel_of_mem_labelCone (p : Label M n) (h : p ∈ labelCone L lam d n) :
    natLabel p.1.toNat p.2.1 (fun j => (p.2.2 j).toNat) = p := by
  rw [mem_labelCone] at h
  exact Prod.ext (Int.toNat_of_nonneg h.1)
    (Prod.ext rfl (funext fun j => Int.toNat_of_nonneg (h.2.1 j)))

/-- Natural exponents subject to the budget after removing the forced powers. -/
abbrev NatConeLabel (d n : ℕ) :=
  {mk : ℕ × M × (Fin n → ℕ) //
    slack (labelWeight L lam mk.1 mk.2.1) + ∑ j, mk.2.2 j ≤ mk.1 * d}

/-- The integral cone and the retained monomial data give the same labels. -/
def labelConeEquiv (d n : ℕ) : labelCone L lam d n ≃ NatConeLabel L lam d n where
  toFun p := ⟨(p.val.1.toNat, p.val.2.1, fun j => (p.val.2.2 j).toNat), by
    apply (natLabel_mem_labelCone L lam d _ _ _).mp
    rw [natLabel_of_mem_labelCone L lam d p.val p.property]
    exact p.property⟩
  invFun p := ⟨natLabel p.val.1 p.val.2.1 p.val.2.2,
    (natLabel_mem_labelCone L lam d _ _ _).mpr p.property⟩
  left_inv p := Subtype.ext (natLabel_of_mem_labelCone L lam d p.val p.property)
  right_inv p := Subtype.ext (Prod.ext (Int.toNat_natCast p.val.1)
    (Prod.ext rfl (funext fun j => Int.toNat_natCast (p.val.2.2 j))))

@[simp] theorem labelConeEquiv_symm_val (d n : ℕ) (p : NatConeLabel L lam d n) :
    ((labelConeEquiv L lam d n).symm p).val = natLabel p.val.1 p.val.2.1 p.val.2.2 :=
  rfl

end Cutting.Degeneration

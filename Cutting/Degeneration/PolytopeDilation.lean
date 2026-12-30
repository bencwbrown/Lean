module

public import Cutting.Degeneration.ConeDiagonal
public import Cutting.Degeneration.Veronese

/-!
# Characters of the Veronese and the cut polytope

In degree m of the N-th Veronese the original tensor degree is mN. It
determines the missing coordinate of a label from its torus character.
Thus each weight space in the graded algebra consists of multiples of
one monomial, and the weights are the lattice points of mN times the
cut polytope. This calculation takes place in the homogeneous algebra.
-/

@[expose] public noncomputable section

open AddMonoidAlgebra Cutting.Hypertoric

namespace Cutting.Degeneration

variable {ι M κ : Type} [AddCommGroup M] (L : M →+ (ι → ℤ))
  (lam : ι → ℤ) (d n : ℕ)

section Characters

variable (K : Type) [CommRing K]

/-- Read the Laurent monomial contributed by each label in the coaction. -/
theorem coneCoaction_coeff (f : AddMonoidAlgebra K (labelCone L lam d n))
    (p : labelCone L lam d n) :
    (coneCoaction L lam d n K f).coeff p = single p.val.2 (f.coeff p) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, coeff_add, add_apply, hx, hy, coeff_add,
      add_apply, single_add]
  | single q c =>
    classical
    rw [coneCoaction_single]
    by_cases h : p = q
    · subst q
      simp
    · simp [h]

variable (N : ℕ) (hN : 0 < N) (m : ℕ) (v : torusLattice M n)

/-- The character v occurs if there is a nonzero homogeneous element on
which the coaction acts by the Laurent monomial of exponent v. The
eigenvector equation is written coefficientwise in K[Λ][C]. -/
def veroneseWeight : Prop :=
  ∃ f : veronese (coneGrade L lam d n K) N,
    f ∈ veroneseGrade (coneGrade L lam d n K) N hN m ∧ f.val ≠ 0 ∧
      ∀ p, (coneCoaction L lam d n K f.val).coeff p = single v (f.val.coeff p)

/-- In a fixed Veronese degree, a nonzero eigenvector is a single
monomial with scalar coefficient. Both the degree and the character are
needed here to determine the entire label. -/
theorem veronese_eigenvector_single (f : veronese (coneGrade L lam d n K) N)
    (hf : f ∈ veroneseGrade (coneGrade L lam d n K) N hN m) (hne : f.val ≠ 0)
    (hw : ∀ p, (coneCoaction L lam d n K f.val).coeff p = single v (f.val.coeff p)) :
    ∃ p : labelCone L lam d n, p.val = ((↑(m * N) : ℤ), v) ∧
      f.val.coeff p ≠ 0 ∧ f.val = single p (f.val.coeff p) := by
  have label (p : labelCone L lam d n) (hp : f.val.coeff p ≠ 0) :
      p.val = ((↑(m * N) : ℤ), v) := by
    have hd := (mem_coneGrade L lam d n K (m * N) f.val).mp hf p hp
    have hv := (single_left_inj hp).mp ((coneCoaction_coeff L lam d n K f.val p).symm.trans
      (hw p))
    exact Prod.ext (by rw [← hd, Int.toNat_of_nonneg p.property.1]) hv
  obtain ⟨p, hp⟩ : ∃ p, f.val.coeff p ≠ 0 := by
    by_contra! h
    exact hne (AddMonoidAlgebra.ext (Finsupp.ext h))
  refine ⟨p, label p hp, hp, AddMonoidAlgebra.ext (Finsupp.ext fun q => ?_)⟩
  by_cases h : q = p
  · subst q
    simp
  · have hq : f.val.coeff q = 0 := by
      by_contra hne'
      exact h (Subtype.ext ((label q hne').trans (label p hp).symm))
    simp [h, hq]

theorem veroneseWeight_iff_label [Nontrivial K] :
    veroneseWeight L lam d n K N hN m v ↔
      ((↑(m * N) : ℤ), v) ∈ labelCone L lam d n := by
  constructor
  · rintro ⟨f, hf, hne, hw⟩
    obtain ⟨p, he, _⟩ := veronese_eigenvector_single L lam d n K N hN m v f hf hne hw
    rw [← he]
    exact p.property
  · intro h
    let p : labelCone L lam d n := ⟨((↑(m * N) : ℤ), v), h⟩
    have hp : single p (1 : K) ∈ coneGrade L lam d n K (m * N) := by
      simpa only [p, Int.toNat_natCast] using monomial_mem_coneGrade L lam d n K p
    refine ⟨⟨single p 1, mem_veronese _ N hp⟩, hp, single_ne_zero.mpr one_ne_zero, ?_⟩
    intro q
    rw [coneCoaction_coeff]
    classical
    change single q.val.2 ((single p (1 : K)).coeff q) = single v _
    by_cases he : q = p
    · subst q
      rfl
    · simp [he]

end Characters

variable [Fintype ι]

/-- Regrouping the degrees multiplies both the affine shift and the
budget by N, leaving the character coordinates unchanged. -/
theorem labelCone_iff_scaled (N m : ℕ) (v : torusLattice M n) :
    ((↑(m * N) : ℤ), v) ∈ labelCone L lam d n ↔
      (∀ j, 0 ≤ v.2 j) ∧
        (slack (labelWeight L (N • lam) m v.1) : ℤ) + ∑ j, v.2 j ≤
          (m : ℤ) * (N * (d : ℤ)) := by
  have hw : labelWeight L lam (↑(m * N)) v.1 = labelWeight L (N • lam) m v.1 := by
    simp only [labelWeight, Nat.cast_mul, mul_smul, natCast_zsmul]
  rw [mem_labelCone]
  dsimp only
  rw [and_iff_right (Int.natCast_nonneg _), hw, Nat.cast_mul, mul_assoc]

/-- Coordinates of the cut polytope are the residual point and the
retained exponents. The axial exponent is the unused budget. -/
def cutPolytope (U : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) (d n : ℕ) :
    Set ((κ → ℝ) × (Fin n → ℝ)) :=
  {w | (∀ j, 0 ≤ w.2 j) ∧
    realSlack (fun i => U w.1 i + (lam i : ℝ)) + ∑ j, w.2 j ≤ (d : ℝ)}

private theorem sum_div_real {α : Type} [Fintype α] (f : α → ℝ) (a : ℝ) :
    (∑ i, f i) / a = ∑ i, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem realSlack_div (ℓ : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    realSlack (fun i => ℓ i / a) = realSlack ℓ / a := by
  rw [realSlack, realSlack, sum_div_real]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← max_div_div_right ha.le, zero_div, neg_div]

/-- Divide a positive-degree label by its degree to take the slice at
height one. Only compatibility with U is required of the lift. -/
theorem labelCone_iff_cutPolytope (lift : M → κ → ℝ)
    (U : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hU : ∀ x i, U (lift x) i = (L x i : ℝ))
    (a : ℕ) (ha : 0 < a) (v : torusLattice M n) :
    ((a : ℤ), v) ∈ labelCone L lam d n ↔
      ((a : ℝ)⁻¹ • lift v.1, fun j => (v.2 j : ℝ) / a) ∈ cutPolytope U lam d n := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hw : (fun i => U ((a : ℝ)⁻¹ • lift v.1) i + (lam i : ℝ)) =
      fun i => (labelWeight L lam a v.1 i : ℝ) / a := by
    funext i
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hU, labelWeight, Pi.add_apply,
      Pi.smul_apply, zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      eq_div_iff ha'.ne', add_mul, mul_comm (a : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ ha'.ne',
      mul_one, add_comm, mul_comm (lam i : ℝ)]
    norm_cast
  rw [mem_labelCone_real]
  simp only [Int.cast_natCast, and_iff_right ha'.le, cutPolytope, Set.mem_ofPred_eq, hw,
    realSlack_div _ ha', ← sum_div_real, ← add_div, div_le_iff₀ ha', mul_comm (d : ℝ),
    le_div_iff₀ ha', zero_mul]

variable (K : Type) [CommRing K] [Nontrivial K] (N : ℕ) (hN : 0 < N)
  (m : ℕ) (v : torusLattice M n)

theorem veroneseWeight_iff_scaled :
    veroneseWeight L lam d n K N hN m v ↔
      (∀ j, 0 ≤ v.2 j) ∧
        (slack (labelWeight L (N • lam) m v.1) : ℤ) + ∑ j, v.2 j ≤
          (m : ℤ) * (N * (d : ℤ)) :=
  (veroneseWeight_iff_label L lam d n K N hN m v).trans (labelCone_iff_scaled L lam d n N m v)

/-- At every positive degree m, the occurring characters are exactly the
lattice points of mN times the cut polytope. -/
theorem veroneseWeight_iff_cutPolytope (lift : M → κ → ℝ)
    (U : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hU : ∀ x i, U (lift x) i = (L x i : ℝ))
    (hm : 0 < m) :
    veroneseWeight L lam d n K N hN m v ↔
      ((↑(m * N) : ℝ)⁻¹ • lift v.1, fun j => (v.2 j : ℝ) / ↑(m * N)) ∈
        cutPolytope U lam d n :=
  (veroneseWeight_iff_label L lam d n K N hN m v).trans
    (labelCone_iff_cutPolytope L lam d n lift U hU (m * N) (Nat.mul_pos hm hN) v)

end Cutting.Degeneration

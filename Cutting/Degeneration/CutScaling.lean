module

public import Cutting.Degeneration.Scales

/-!
# From individual rows to the cut action

A real exponential in a single row acts by a pair rotation or by the
cutting scalar. On the compact real form the pair rotations are exactly
the given subgroup. We can therefore recover the original compact orbit
from the phases, and lift each compact rotation by changing the tag.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι : Type} [Fintype ι] {n : ℕ} {M : Type} [AddCommGroup M]
variable {P : ι → ι → ℤ} {D : M →+ (ι → ℤ)} {lam : ι → ℤ}
  {E : Set (ι → ℝ)} {K : Subgroup (ι → Circle)}

omit [Fintype ι] in
private theorem physical_rotation (t : ℝ) (x y : ArrayPoint ι n) (r : ι → ℂ) (γ : ℂ)
    (hz : ∀ i : ι, y (some (.inl (.inl i))) = r i * x (some (.inl (.inl i))))
    (hw : ∀ i : ι, y (some (.inl (.inr i))) = γ / r i * x (some (.inl (.inr i))))
    (hs : ∀ j, y (some (.inr j)) = γ * x (some (.inr j))) :
    physical t y = rotateAmbient (Fin n) r γ γ (physical t x) :=
  Prod.ext rfl (Prod.ext (funext hz) (Prod.ext (funext hw)
    (Prod.ext (funext fun j => hs (some j)) (hs none))))

private theorem exp_monomial (a : ℝ) (p v : ι → ℤ) :
    (∏ i, (Real.exp (a * (p i : ℝ)) : ℂ) ^ v i) =
      (Real.exp (a * ((∑ i, p i * v i : ℤ) : ℝ)) : ℂ) := by
  simp only [Int.cast_sum,Int.cast_mul,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_zpow,← Real.exp_intCast_mul,mul_comm (v i : ℝ),mul_assoc]

theorem CutWeights.row_scaling (hw : CutWeights P D lam E K) (d : ℕ) (t : ℝ)
    (x : ArrayPoint ι n) (j : Option ι) (a : ℝ) :
    Scales D lam d t x (fun i => (Real.exp (a * (rows n P lam d j i : ℝ)) : ℂ) * x i) := by
  cases j with
  | none =>
    refine ⟨fun _ => 1,Real.exp a,by simp,Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne',
      by simp,?_,?_⟩
    · apply physical_rotation <;> simp [rows]
    simp [rows,mul_comm a (d : ℝ),Complex.exp_neg,Complex.exp_natCast_mul]
  | some j =>
    refine ⟨fun i => Real.exp (a * (P j i : ℝ)),1,
      fun _ => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne',one_ne_zero,?_,?_,?_⟩
    · intro v
      have h := (hw.integral (D v)).mpr ⟨v,rfl⟩ j
      rw [exp_monomial,h]
      simp
    · apply physical_rotation <;> simp [rows,Complex.exp_neg]
    rw [exp_monomial]
    simp [rows,Complex.exp_neg]

omit [Fintype ι] in
private theorem circle_sum (θ : Circle) (v : ι → ℤ) (s : Finset ι) :
    (∏ i ∈ s, θ ^ v i) = θ ^ (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

private theorem annihilates (hw : CutWeights P D lam E K) (r : ι → Circle) (hr : r ∈ K)
    (v : M) : ∏ i, (r i : ℂ) ^ D v i = 1 := by
  obtain ⟨u,hu⟩ := (hw.phases r).mpr hr
  have he : ∏ i, r i ^ D v i = 1 := by
    have hz := (hw.integral (D v)).mpr ⟨v,rfl⟩
    simp only [hu,← Finset.prod_zpow,← zpow_mul]
    rw [Finset.prod_comm]
    simp_rw [circle_sum,hz]
    simp
  have hc := congrArg Circle.coeHom he
  rw [map_prod,map_one] at hc
  exact hc

theorem CutWeights.orbit_scaling (hw : CutWeights P D lam E K) (d : ℕ) (t : ℝ)
    (x y : ArrayPoint ι n) (hx : x none ≠ 0)
    (h : ∃ (r : ι → Circle) (_ : r ∈ K) (γ : Circle),
      rotateAmbient (Fin n) (fun i => r i) γ γ (physical t x) = physical t y) :
    ∃ b : ℂ, b ≠ 0 ∧ Scales D lam d t x (tagged b (physical t y)) := by
  obtain ⟨r,hr,γ,hrot⟩ := h
  let b := (∏ i, (r i : ℂ) ^ lam i)⁻¹ * ((γ : ℂ)^d)⁻¹ * x none
  have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero
    (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ (Circle.coe_ne_zero _)))
    (inv_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero _)))) hx
  exact ⟨b,hb,fun i => r i,γ,fun _ => Circle.coe_ne_zero _,Circle.coe_ne_zero _,
    annihilates hw r hr,hrot.symm,rfl⟩

theorem CutWeights.scaling_orbit (hw : CutWeights P D lam E K) (d : ℕ) (t : ℝ)
    (x y : ArrayPoint ι n)
    (h : ∃ u : Option ι → Circle, ∀ i, y i =
      ((∏ j, u j ^ rows n P lam d j i : Circle) : ℂ) * x i) :
    ∃ (r : ι → Circle) (_ : r ∈ K) (γ : Circle),
      rotateAmbient (Fin n) (fun i => r i) γ γ (physical t x) = physical t y := by
  obtain ⟨u,hu⟩ := h
  let r := fun i => ∏ j, u (some j) ^ P j i
  have hr := (hw.phases r).mp ⟨fun j => u (some j),fun _ => rfl⟩
  refine ⟨r,hr,u none,Eq.symm (physical_rotation _ _ _ _ _ ?_ ?_ ?_)⟩
  · intro i
    rw [hu,Fintype.prod_option]
    simp [rows,r]
  · intro i
    rw [hu,Fintype.prod_option]
    simp [rows,r,div_eq_mul_inv]
  intro j
  rw [hu,Fintype.prod_option]
  simp [rows]

end Cutting.Degeneration.Transport

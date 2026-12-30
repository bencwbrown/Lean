module

public import Cutting.Degeneration.ScaledPairs
public import Cutting.Degeneration.ScaledVelocity
public import Cutting.Degeneration.GradientLower
import Mathlib.Tactic.Linarith

/-!
# A square-root gradient bound in the split family

Hold s fixed in v = t s and U = (1-t) s. The cut equation bounds s
for t ≤ 1/2. A simultaneous choice of variations of the pairs then
lifts the parameter velocity √t with bounded ambient norm. This proof
uses no lower bound on any residual balance.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {c : ι → ℂ} {p : Ambient ι κ} {t d : ℝ}

private theorem transverse_bound (hd : amount p = d) :
    ‖p.2.2.2.1‖ ≤ Real.sqrt (2 * d) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro j
  apply Real.le_sqrt_of_sq_le
  rw [← Complex.normSq_eq_norm_sq]
  have hw : 0 ≤ ∑ i, coordMoment (p.2.2.1 i) :=
    Finset.sum_nonneg fun _ _ => coordMoment_nonneg _
  have hy := coordMoment_nonneg p.2.2.2.2
  have hj : coordMoment (p.2.2.2.1 j) ≤ ∑ k, coordMoment (p.2.2.2.1 k) :=
    Finset.single_le_sum (f := fun k => coordMoment (p.2.2.2.1 k))
      (fun k _ => coordMoment_nonneg _) (Finset.mem_univ j)
  unfold amount at hd
  rw [coordMoment] at hj
  linarith

private theorem split_axes (hp : p ∈ family L) (he : p.1 = (t : ℂ))
    (ht : t ≤ 1/2) (hd : amount p = d) :
    ∃ (q : ℂ) (s : κ → ℂ), products p = L (q, (t : ℂ) • s) ∧
      p.2.2.2.1 = (1 - (t : ℂ)) • s ∧ ‖s‖ ≤ 2 * Real.sqrt (2 * d) := by
  obtain ⟨⟨q,v⟩,hprod,hlink⟩ := hp
  rw [he] at hlink
  have hs (j : κ) : ∃ w : ℂ, v j = (t : ℂ) * w ∧ p.2.2.2.1 j = (1 - (t : ℂ)) * w :=
    ((axis_coordinate_iff _ _ _).mp (congrFun hlink j)).exists
  choose s hv hu using hs
  have hv' : v = (t : ℂ) • s := funext hv
  have hu' : p.2.2.2.1 = (1 - (t : ℂ)) • s := funext hu
  refine ⟨q,s,hv' ▸ hprod,hu',?_⟩
  have hb := transverse_bound hd
  rw [hu', norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1 - t by linarith)] at hb
  nlinarith [norm_nonneg s]

omit [Fintype ι] [Fintype κ] in
private theorem axis_linear_apply (haxis : L (1,0) = c) (s : κ → ℂ) (q r : ℂ) (i : ι) :
    L (q, r • s) i = c i * q + r * L (0,s) i := by
  have h : (q,r • s) = q • ((1,0) : Axis κ) + r • (0,s) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, haxis, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_comm q]

theorem bounded_parameter_lift (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) (d : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : Ambient ι κ} {t : ℝ}, p ∈ family L → amount p = d →
      p.1 = (t : ℂ) → t ∈ Set.Ioc (0 : ℝ) (1/2) →
      ∃ V, FamilyVelocity L p V ∧ V.1 = (Real.sqrt t : ℂ) ∧ ‖V‖ ≤ C := by
  let M := 2 * Real.sqrt (2*d)
  have hm : 0 ≤ M := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  obtain ⟨C,hC,hpair⟩ := scaled_pairs c hc (‖L‖ * M) (mul_nonneg (norm_nonneg _) hm)
  let D := max 1 (max C M)
  have h1 : 1 ≤ D := le_max_left _ _
  have hC' : C ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm' : M ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨D,zero_lt_one.trans_le h1,?_⟩
  intro p t hp hd he ht
  obtain ⟨q,s,hp',hu,hs⟩ := split_axes hp he ht.2 hd
  have hb (i : ι) : ‖L (0,s) i‖ ≤ ‖L‖ * M := by
    refine (norm_le_pi_norm _ i).trans ((L.le_opNorm (0,s)).trans ?_)
    exact mul_le_mul_of_nonneg_left (by rw [Prod.norm_def,norm_zero]; exact max_le hm hs)
      (norm_nonneg _)
  have hz (i : ι) : p.2.1 i * p.2.2.1 i = c i * q + (t : ℂ) * L (0,s) i :=
    (congrFun hp' i).trans (axis_linear_apply haxis s q _ i)
  obtain ⟨u,Z,W,hzw⟩ := hpair t ht.1 q _ _ _ hb hz
  have htan := scaled_velocity (u := u) he hu hp' (fun i => (hzw i).1)
    (fun i => (hzw i).2.1.trans (axis_linear_apply haxis s u _ i).symm)
  refine ⟨_,htan,rfl,?_⟩
  have hr : ‖(Real.sqrt t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith [ht.2])
  simp only [Prod.norm_def, max_le_iff, norm_neg, norm_smul, norm_zero]
  refine ⟨hr.trans h1, ?_, ?_, ?_, zero_le_one.trans h1⟩
  · exact ((pi_norm_le_iff_of_nonneg hC.le).mpr fun i => (hzw i).2.2.1).trans hC'
  · exact ((pi_norm_le_iff_of_nonneg hC.le).mpr fun i => (hzw i).2.2.2).trans hC'
  · exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (hs.trans hm')

/-- The constant works simultaneously on all cut levels with the same
d and L, including zero pairs. Only the defining gradient identity enters. -/
theorem split_gradient_bound (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) (d : ℝ) :
    ∃ R : GradientRate, R.γ = 1/2 ∧ ∀ {p g : Ambient ι κ} {t : ℝ},
      p ∈ family L → amount p = d → p.1 = (t : ℂ) → t ∈ Set.Ioc (0 : ℝ) (1/2) →
      IsFamilyGradient L p g → R.lower t ≤ flatSpeed g := by
  obtain ⟨C,hC,hv⟩ := bounded_parameter_lift haxis hc d
  obtain ⟨R,hγ,h⟩ := gradientRate_of_tangent ι κ C hC
  refine ⟨R,hγ,?_⟩
  intro p g t hp hd he ht hg
  obtain ⟨V,hV,h1,hb⟩ := hv hp hd he ht
  exact h ht.1 hg hV h1 hb

end Cutting.Degeneration.Transport

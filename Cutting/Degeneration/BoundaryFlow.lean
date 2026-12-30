module

public import Cutting.Degeneration.RegularTransport
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Exact transport at equality in the slack bound

If the slack consumes the entire cut level, the moment equations force
all products, U and y to vanish. Holding the remaining coordinates
fixed then gives a line in the family. Its scaled tangent represents
the gradient against all curve velocities, even at zero parameter.
-/

@[expose] public noncomputable section

open Filter Topology Cutting.Hypertoric
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ}

private theorem moment_zero {z : ℂ} (h : coordMoment z = 0) : z = 0 :=
  Complex.normSq_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right two_ne_zero)

theorem boundary_vanishing (h : realSlack ℓ = d)
    {p : Ambient ι κ} (hp : p ∈ joint L ℓ d) :
    products p = 0 ∧ p.2.2.2.1 = 0 ∧ p.2.2.2.2 = 0 := by
  have hs := realSlack_le_sum (a := fun i => coordMoment (p.2.1 i))
    (b := fun i => coordMoment (p.2.2.1 i)) (fun _ => coordMoment_nonneg _)
    (fun _ => coordMoment_nonneg _)
  change realSlack (balance p) ≤ _ at hs
  have hs' : realSlack (balance p) = d := hp.2.1 ▸ h
  have hU := fun (j : κ) (_ : j ∈ Finset.univ) => coordMoment_nonneg (p.2.2.2.1 j)
  have hy := coordMoment_nonneg p.2.2.2.2
  have hd := hp.2.2
  unfold amount at hd
  have he : realSlack (balance p) = ∑ i, coordMoment (p.2.2.1 i) := by
    linarith only [hs,hs',hy,hd,Finset.sum_nonneg hU]
  have hu : ∑ j, coordMoment (p.2.2.2.1 j) = 0 := by
    linarith only [he,hs',hy,hd,Finset.sum_nonneg hU]
  refine ⟨?_, funext fun j => moment_zero
    ((Finset.sum_eq_zero_iff_of_nonneg hU).mp hu j (Finset.mem_univ j)),
    moment_zero (by linarith only [he,hs',hu,hd])⟩
  have hzw := (realSlack_eq_sum_iff (a := fun i => coordMoment (p.2.1 i))
    (b := fun i => coordMoment (p.2.2.1 i)) (fun _ => coordMoment_nonneg _)
    (fun _ => coordMoment_nonneg _)).mp he
  funext i
  exact mul_eq_zero.mpr ((hzw i).imp moment_zero moment_zero)

omit [Fintype ι] [Fintype κ] in
private theorem boundary_line {p : Ambient ι κ} (hp : products p = 0)
    (hu : p.2.2.2.1 = 0) : p ∈ family L := by
  refine ⟨0, by rw [map_zero,hp], ?_⟩
  simp [hu]

private theorem boundary_move (h : realSlack ℓ = d)
    {p : Ambient ι κ} (hp : p ∈ joint L ℓ d) (t : ℝ) :
    ((t : ℂ),p.2) ∈ levelAt L ℓ d t := by
  obtain ⟨hz,hu,_⟩ := boundary_vanishing h hp
  exact ⟨⟨boundary_line hz hu,hp.2⟩,rfl⟩

/-- The path is parametrised by the remaining real base coordinate. -/
def boundaryPath (t : ℝ) (a : levelAt L ℓ d 1) : Ambient ι κ := ((t : ℂ),a.val.2)

theorem boundaryPath_continuous (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (d : ℝ) :
    Continuous (fun z : ℝ × levelAt L ℓ d 1 => boundaryPath z.1 z.2) :=
  (Complex.continuous_ofReal.comp continuous_fst).prodMk
    (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd))

theorem boundaryPath_one (a : levelAt L ℓ d 1) : boundaryPath 1 a = a.val :=
  Prod.ext a.property.2.symm rfl

theorem boundaryPath_mem (h : realSlack ℓ = d) (a : levelAt L ℓ d 1) (t : ℝ) :
    boundaryPath t a ∈ levelAt L ℓ d t :=
  boundary_move h a.property.1 t

theorem boundaryPath_surjective (h : realSlack ℓ = d) (t : ℝ) (b : levelAt L ℓ d t) :
    ∃ a : levelAt L ℓ d 1, boundaryPath t a = b.val :=
  ⟨⟨_,boundary_move h b.property.1 1⟩,Prod.ext b.property.2.symm rfl⟩

/-- The two representatives can be tested against one another, without
assuming that the set of curve velocities is a vector space. -/
theorem IsFamilyGradient.unique {p X Y : Ambient ι κ}
    (hX : IsFamilyGradient L p X) (hY : IsFamilyGradient L p Y) : X = Y := by
  by_contra h
  have hp := flatMetric_pos (sub_ne_zero.mpr h)
  simp only [map_sub, sub_apply, hX.2 X hX.1, hX.2 Y hY.1,
    hY.2 X hX.1, hY.2 Y hY.1, sub_self, lt_self_iff_false] at hp

/-- In the period-one metric the gradient is the parameter vector
multiplied by 2π. -/
private theorem boundary_gradient_spec (h : realSlack ℓ = d) {p : Ambient ι κ}
    (hp : p ∈ joint L ℓ d) :
    IsFamilyGradient L p (((2 * Real.pi : ℝ) : ℂ),0) := by
  let G : Ambient ι κ := (((2 * Real.pi : ℝ) : ℂ),0)
  constructor
  · refine ⟨fun t : ℝ => p + t • G, by simp, ?_, ?_⟩
    · simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const G).const_add p)
    obtain ⟨hz,hu,_⟩ := boundary_vanishing h hp
    refine Eventually.of_forall fun t => ?_
    change p + t • G ∈ family L
    have he : p + t • G = (p.1 + t • G.1, p.2) :=
      Prod.ext rfl (by simp [G])
    rw [he]
    exact boundary_line hz hu
  · intro V _
    rw [flatMetric_apply]
    simp only [planeDot,Complex.ofReal_re,Complex.ofReal_im,Prod.fst_zero,
      Prod.snd_zero,Pi.zero_apply,Complex.zero_re,Complex.zero_im,zero_mul,add_zero,
      Finset.sum_const_zero]
    exact mul_div_cancel_left₀ _ (mul_pos zero_lt_two Real.pi_pos).ne'

theorem boundary_gradient (h : realSlack ℓ = d) {p : Ambient ι κ}
    (hp : p ∈ joint L ℓ d) :
    familyGradient L p = (((2 * Real.pi : ℝ) : ℂ),0) := by
  have hg := boundary_gradient_spec h hp
  exact IsFamilyGradient.unique (Classical.epsilon_spec (Exists.intro _ hg)) hg

theorem boundary_field (h : realSlack ℓ = d) {p : Ambient ι κ}
    (hp : p ∈ joint L ℓ d) :
    -(familyField L p) = (1,0) := by
  have hg : IsFamilyGradient L p (familyGradient L p) := by
    rw [boundary_gradient h hp]
    exact boundary_gradient_spec h hp
  have hs : familyGradSq L p = 2 * Real.pi := by
    rw [familyGradSq, hg.2 _ hg.1, boundary_gradient h hp, Complex.ofReal_re]
  rw [familyField,hs,boundary_gradient h hp, neg_smul, neg_neg]
  refine Prod.ext ?_ (smul_zero _)
  change (2 * Real.pi)⁻¹ • ((2 * Real.pi : ℝ) : ℂ) = 1
  rw [Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (mul_pos zero_lt_two Real.pi_pos).ne',
    Complex.ofReal_one]

theorem boundaryPath_deriv (h : realSlack ℓ = d) (a : levelAt L ℓ d 1) (t : ℝ) :
    HasDerivAt (fun u => boundaryPath u a) (-(familyField L (boundaryPath t a))) t := by
  rw [boundary_field h (boundaryPath_mem h a t).1]
  exact (Complex.ofRealCLM.hasDerivAt (x := t)).prodMk (hasDerivAt_const t a.val.2)

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.PairVelocity
public import Cutting.Degeneration.TransportFamily
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Differentiate the family and all real constraints simultaneously

The last output records the parameter itself. Full rank will therefore
give the submersion assertion even on the common real moment level.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

abbrev Equations (ι κ : Type*) := (ι → ℂ) × (κ → ℂ) × (ι → ℝ) × ℝ

def link (x : Graph ι κ) : κ → ℂ :=
  x.2.2 - x.1.1 • (x.2.2 + x.1.2.2.2.1)

def systemMap (L : Axis κ →L[ℂ] (ι → ℂ)) (x : Graph ι κ) : Equations ι κ × ℂ :=
  ((products x.1 - L x.2, link x, balance x.1, amount x.1), x.1.1)

theorem amount_smooth : ContDiff ℝ ∞ (amount (ι := ι) (κ := κ)) := by
  have hc := coordMoment_contDiff
  unfold amount
  refine ((ContDiff.sum fun i _ => hc.comp (by fun_prop)).add (hc.comp (by fun_prop))).add
    (ContDiff.sum fun i _ => hc.comp (by fun_prop))

theorem systemMap_smooth (L : Axis κ →L[ℂ] (ι → ℂ)) : ContDiff ℝ ∞ (systemMap L) := by
  have hc := coordMoment_contDiff
  have hL : ContDiff ℝ ∞ L := (L.restrictScalars ℝ).contDiff
  have hb : ContDiff ℝ ∞ (balance (ι := ι) (κ := κ)) := by
    refine contDiff_pi.mpr fun i => ?_
    unfold balance
    exact (hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))
  have hp := (products_smooth (ι := ι) (κ := κ)).restrict_scalars ℝ
  have ht : ContDiff ℝ ∞ (link (ι := ι) (κ := κ)) := by
    unfold link
    fun_prop
  exact (((hp.comp contDiff_fst).sub (hL.comp contDiff_snd)).prodMk
    (ht.prodMk ((hb.comp contDiff_fst).prodMk (amount_smooth.comp contDiff_fst)))).prodMk contDiff_fst.fst

def amountVelocity (a u : Ambient ι κ) : ℝ :=
  (∑ i, dot (a.2.2.1 i) (u.2.2.1 i)) + dot a.2.2.2.2 u.2.2.2.2 +
    ∑ j, dot (a.2.2.2.1 j) (u.2.2.2.1 j)

theorem amount_fderiv (a u : Ambient ι κ) :
    fderiv ℝ amount a u = amountVelocity a u := by
  have h := hasFDerivAt_id (𝕜 := ℝ) a
  have hw := hasFDerivAt_pi'.mp h.snd.snd.fst
  have hU := hasFDerivAt_pi'.mp h.snd.snd.snd.fst
  have hd := coordMoment_contDiff.differentiable (by simp)
  have he := ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hd _).hasFDerivAt.comp a (hw i)).add
    ((hd _).hasFDerivAt.comp a h.snd.snd.snd.snd)).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hd _).hasFDerivAt.comp a (hU j))
  erw [he.fderiv]
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    coordMoment_dot]
  rfl

/-- Linearisation in the ambient metric coordinates and the redundant
inverse-image coordinates. In particular neither endpoint requires a division. -/
def differential (L : Axis κ →L[ℂ] (ι → ℂ)) (x t : Graph ι κ) : Equations ι κ × ℂ :=
  (((fun i => x.1.2.1 i * t.1.2.2.1 i + x.1.2.2.1 i * t.1.2.1 i) - L t.2,
    t.2.2 - (x.1.1 • (t.2.2 + t.1.2.2.2.1) + t.1.1 • (x.2.2 + x.1.2.2.2.1)),
    fun i => dot (x.1.2.1 i) (t.1.2.1 i) - dot (x.1.2.2.1 i) (t.1.2.2.1 i),
    amountVelocity x.1 t.1), t.1.1)

set_option maxHeartbeats 900000 in
theorem systemMap_fderiv (L : Axis κ →L[ℂ] (ι → ℂ)) (x t : Graph ι κ) :
    fderiv ℝ (systemMap L) x t = differential L x t := by
  have h := hasFDerivAt_id (𝕜 := ℝ) x
  have hz := hasFDerivAt_pi'.mp h.fst.snd.fst
  have hw := hasFDerivAt_pi'.mp h.fst.snd.snd.fst
  have hd := coordMoment_contDiff.differentiable (by simp)
  have hp := hasFDerivAt_pi.mpr fun i => (hz i).mul (hw i)
  have hb := hasFDerivAt_pi.mpr fun i =>
    ((hd _).hasFDerivAt.comp x (hz i)).sub ((hd _).hasFDerivAt.comp x (hw i))
  have hL := (L.restrictScalars ℝ).hasFDerivAt.comp x h.snd
  have ht := h.snd.snd.sub (h.fst.fst.smul (h.snd.snd.add h.fst.snd.snd.snd.fst))
  have he := ((hp.sub hL).prodMk (ht.prodMk (hb.prodMk
    (((amount_smooth.differentiable (by simp)) x.1).hasFDerivAt.comp x h.fst)))).prodMk h.fst.fst
  erw [he.fderiv]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_))) rfl
  · exact congrArg₂ (· - ·) (coordMoment_dot _ _) (coordMoment_dot _ _)
  · exact amount_fderiv x.1 t.1

end Cutting.Degeneration.Transport

/-!
## Full rank on the joint level

First prescribe every velocity except that of the cutting moment.
Then correct the latter by a radial variation tangent to all the other
constraints. The strict slack inequality makes this correction effective.
-/

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Cutting.Hypertoric
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ}

def radialSpeed (a : Ambient ι κ) : ℝ :=
  (∑ i, speed (a.2.1 i) (a.2.2.1 i)) + Complex.normSq a.2.2.2.2 +
    ∑ j, Complex.normSq (a.2.2.2.1 j)

theorem radialSpeed_pos (h : RegularLevel ℓ d) {a : Ambient ι κ} (ha : a ∈ joint L ℓ d) :
    0 < radialSpeed a := by
  have hp := fun (i : ι) (_ : i ∈ Finset.univ) => speed_nonneg (a.2.1 i) (a.2.2.1 i)
  have hU := fun (j : κ) (_ : j ∈ Finset.univ) => Complex.normSq_nonneg (a.2.2.2.1 j)
  have hy := Complex.normSq_nonneg a.2.2.2.2
  have hb := add_nonneg (Finset.sum_nonneg hp) hy
  refine lt_of_le_of_ne (add_nonneg hb (Finset.sum_nonneg hU)) ?_
  intro he
  obtain ⟨hc, hu⟩ := (add_eq_zero_iff_of_nonneg hb (Finset.sum_nonneg hU)).mp he.symm
  obtain ⟨hs, hy'⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hp) hy).mp hc
  have hpair (i : ι) : coordMoment (a.2.1 i) = 0 ∨ coordMoment (a.2.2.1 i) = 0 := by
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hs i (Finset.mem_univ i)
    have heq : a.2.1 i * a.2.2.1 i = 0 := by
      by_contra hn
      exact (speed_pos hn).ne' hp0
    rcases mul_eq_zero.mp heq with hz | hw
    · exact .inl (by rw [hz, coordMoment_zero])
    · exact .inr (by rw [hw, coordMoment_zero])
  have heq := (realSlack_eq_sum_iff (a := fun i => coordMoment (a.2.1 i))
    (b := fun i => coordMoment (a.2.2.1 i)) (fun _ => coordMoment_nonneg _)
    (fun _ => coordMoment_nonneg _)).mpr hpair
  change realSlack (balance a) = _ at heq
  rw [ha.2.1] at heq
  apply h.1.ne
  rw [heq, ← ha.2.2, amount]
  have hz (j : κ) : a.2.2.2.1 j = 0 :=
    Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hU).mp hu j (Finset.mem_univ j))
  simp [hz, Complex.normSq_eq_zero.mp hy']

theorem active_pair (h : RegularLevel ℓ d) {a : Ambient ι κ} (ha : a ∈ joint L ℓ d) (i : ι) :
    a.2.1 i ≠ 0 ∨ a.2.2.1 i ≠ 0 := by
  have hn := (joint_bound h ha i).2
  unfold chosen at hn
  split at hn
  · exact Or.inl hn
  · exact Or.inr hn

/-- No constraint on the parameter velocity. To create the prescribed
link velocity b take δv = b + δτ (v + U), δU = -δv. -/
theorem lift_except_amount (h : RegularLevel ℓ d) {x : Graph ι κ} (hx : x.1 ∈ joint L ℓ d)
    (p : ι → ℂ) (b : κ → ℂ) (m : ι → ℝ) (t : ℂ) :
    ∃ u : Graph ι κ, ∃ c : ℝ, differential L x u = ((p, b, m, c), t) := by
  let dv := b + t • (x.2.2 + x.1.2.2.2.1)
  let db : Axis κ := (0, dv)
  choose dz dw he hm using fun i => pair_lift (active_pair h hx i) (p i + L db i) (m i)
  let u : Graph ι κ := ((t, dz, dw, -dv, 0), db)
  refine ⟨u, amountVelocity x.1 u.1,
    Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext ?_ (Prod.ext (funext hm) rfl))) rfl⟩
  · change x.1.2.1 i * dw i + x.1.2.2.1 i * dz i - L db i = p i
    rw [add_comm, he i, add_sub_cancel_right]
  · change dv - (x.1.1 • (dv + -dv) + t • (x.2.2 + x.1.2.2.2.1)) = b
    rw [add_neg_cancel, smul_zero, zero_add]
    exact add_sub_cancel_right _ _

/-- Rescale all products and the free U and y entries. Lift the radial
product velocities keeping all the moment differences fixed. -/
theorem radial_lift (h : RegularLevel ℓ d) {x : Graph ι κ} (hx : x.1 ∈ joint L ℓ d)
    (he : products x.1 = L x.2) (ht : link x = 0) :
    ∃ u : Graph ι κ, differential L x u = ((0, 0, 0, radialSpeed x.1), 0) := by
  choose dz dw hp hm hw using fun i => pair_radial (active_pair h hx i)
  let u : Graph ι κ := ((0, dz, dw, x.1.2.2.2.1, x.1.2.2.2.2), x.2)
  refine ⟨u, Prod.ext (Prod.ext (funext fun i => ?_)
    (Prod.ext ?_ (Prod.ext (funext hm) ?_))) rfl⟩
  · change x.1.2.1 i * dw i + x.1.2.2.1 i * dz i - L x.2 i = 0
    rw [add_comm, hp i, ← he]
    exact sub_self _
  · change x.2.2 - (x.1.1 • (x.2.2 + x.1.2.2.2.1) +
      (0 : ℂ) • (x.2.2 + x.1.2.2.2.1)) = 0
    rw [zero_smul, add_zero]
    exact ht
  · change amountVelocity x.1 u.1 = radialSpeed x.1
    simp only [amountVelocity, u, hw, dot_self, radialSpeed]

theorem joint_surjective (h : RegularLevel ℓ d) {x : Graph ι κ} (hx : x.1 ∈ joint L ℓ d)
    (he : products x.1 = L x.2) (ht : link x = 0) :
    Function.Surjective (fderiv ℝ (systemMap L) x) := by
  rintro ⟨⟨p, b, m, r⟩, t⟩
  obtain ⟨u, c, hu⟩ := lift_except_amount h hx p b m t
  obtain ⟨v, hv⟩ := radial_lift h hx he ht
  have hs := (radialSpeed_pos h hx).ne'
  refine ⟨u + ((r - c) / radialSpeed x.1) • v, ?_⟩
  rw [map_add, map_smul, systemMap_fderiv, hu, systemMap_fderiv, hv]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul,
    div_mul_cancel₀ _ hs, add_sub_cancel]

end Cutting.Degeneration.Transport

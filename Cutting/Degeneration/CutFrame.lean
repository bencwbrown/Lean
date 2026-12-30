module

public import Cutting.Degeneration.CutWeights
import Mathlib.Tactic.LinearCombination

/-!
# Recovering the algebraic coordinates without dividing by the parameter

In metric coordinates write L⁻¹(zw) = (q,v). The graph equation
gives v = ts and U = (1-t)s with s = v + U. This formula gives the
inverse even at the two endpoints.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

structure CutFrame (L : Axis (Fin n) →L[ℂ] (ι → ℂ)) (A : ι → Fin n → ℂ)
    (c : ι → ℂ) (R : (ι → ℂ) →L[ℂ] Axis (Fin n)) : Prop where
  nz : ∀ i, c i ≠ 0
  form : ∀ b i, L b i = c i * (b.1 + ∑ j, A i j * b.2 j)
  left : Function.LeftInverse R L

def pairCoords (c : ι → ℂ) (p : Ambient ι (Fin n)) : (ι ⊕ ι) → ℂ
  | .inl i => p.2.1 i
  | .inr i => p.2.2.1 i / c i

def slotCoords (R : (ι → ℂ) →L[ℂ] Axis (Fin n)) (p : Ambient ι (Fin n)) : Slots n → ℂ :=
  Fin.cons (R (products p)).1 (Fin.cons p.2.2.2.2 ((R (products p)).2 + p.2.2.2.1))

def pointsAt (L : Axis (Fin n) →L[ℂ] (ι → ℂ)) (t : ℝ) : Set (ArrayPoint ι n) :=
  {x | physical t x ∈ family L}

variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {A : ι → Fin n → ℂ}
  {c : ι → ℂ} {R : (ι → ℂ) →L[ℂ] Axis (Fin n)} {t : ℝ}

theorem CutFrame.closed (H : CutFrame L A c R) (t : ℝ) : IsClosed (pointsAt L t) :=
  (family_closed H.left.injective).preimage (continuous_physical t)

omit [Fintype ι] in
theorem CutFrame.decode (H : CutFrame L A c R) {p : Ambient ι (Fin n)} (hp : p ∈ family L) (j : Fin n) :
    (R (products p)).2 j = p.1 * slotCoords R p j.succ.succ ∧
    p.2.2.2.1 j = (1-p.1) * slotCoords R p j.succ.succ := by
  have h := congrFun (recover H.left hp).2 j
  simp only [Pi.smul_apply,smul_eq_mul] at h
  simp only [slotCoords,Fin.cons_succ,Pi.add_apply]
  constructor
  · linear_combination h
  · linear_combination -h

omit [Fintype ι] in
theorem eval_axis (A : ι → Fin n → ℂ) (t : ℝ) (q : Slots n → ℂ) (i : ι) :
    MvPolynomial.eval q (axis A (t : ℂ) i) =
      q 0 + (t : ℂ) * ∑ j, A i j * q j.succ.succ := by simp [axis]

omit [Fintype ι] in
theorem CutFrame.relation (H : CutFrame L A c R) (x : pointsAt L t) (i : ι) :
    pairCoords c (physical t x.val) (.inl i) * pairCoords c (physical t x.val) (.inr i) =
      MvPolynomial.eval (slotCoords R (physical t x.val)) (axis A (t : ℂ) i) := by
  let p := physical t x.val
  have hp : p ∈ family L := x.property
  rw [eval_axis,pairCoords,pairCoords,← mul_div_assoc]
  change products p i / c i = slotCoords R p 0 + p.1 * ∑ j, A i j * slotCoords R p j.succ.succ
  have he := congrFun (recover H.left hp).1 i
  rw [he,H.form,mul_div_cancel_left₀ _ (H.nz i), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [(H.decode hp j).1, mul_left_comm]

def CutFrame.eval (H : CutFrame L A c R) (x : pointsAt L t) :
    Tagged (axis A (t : ℂ)) →ₐ[ℂ] ℂ :=
  pairPoint _ (pairCoords c (physical t x.val)) (slotCoords R (physical t x.val))
    (H.relation x) (x.val none)

theorem CutFrame.continuous_eval (H : CutFrame L A c R) (a : Tagged (axis A (t : ℂ))) :
    Continuous fun x : pointsAt L t => H.eval x a := by
  have hp : Continuous fun x : pointsAt L t => physical t x.val :=
    (continuous_physical t).comp continuous_subtypeVal
  apply continuous_pairPoint _ (fun x => pairCoords c (physical t x.val))
    (fun x => slotCoords R (physical t x.val)) (fun x => H.relation x)
    (fun x => x.val none) _ _ _ a
  · apply continuous_pi
    rintro (i|i) <;> simp only [pairCoords] <;> fun_prop
  · have hr : Continuous fun x : pointsAt L t => R (products (physical t x.val)) :=
      R.continuous.comp (products_smooth.continuous.comp hp)
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => ?_) k) j <;>
      simp only [slotCoords,Fin.cons_zero,Fin.cons_succ,Pi.add_apply]
    · exact hr.fst
    · exact hp.snd.snd.snd.snd
    · exact ((continuous_apply _).comp hr.snd).add ((continuous_apply _).comp hp.snd.snd.snd.fst)
  · exact (continuous_apply none).comp continuous_subtypeVal

end Cutting.Degeneration.Transport

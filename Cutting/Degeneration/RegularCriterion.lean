module

public import Cutting.Degeneration.RegularFamily
import Mathlib.Tactic.Ring

/-!
# Exactly which levels have full rank upstairs?

The section with all products zero is defined even on the walls.
At this point we can detect both ways in which full rank may fail.
The differential includes the parameter and all the equations in the
graph presentation, prior to any compact quotient.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ}

/-- Positive real representative, extended by zero for nonpositive input. -/
def coreEntry (r : ℝ) : ℂ := Real.sqrt (2 * max 0 r)

theorem coreEntry_moment (r : ℝ) : coordMoment (coreEntry r) = max 0 r := by
  rw [coordMoment, coreEntry, Complex.normSq_ofReal,
    Real.mul_self_sqrt (mul_nonneg zero_le_two (le_max_left _ _))]
  ring

theorem coreEntry_zero {r : ℝ} (hr : r ≤ 0) : coreEntry r = 0 := by
  simp [coreEntry, max_eq_left hr]

/-- The same point of the extended core works for every parameter. -/
def corePoint (κ : Type*) (ℓ : ι → ℝ) (d : ℝ) (t : ℂ) : Graph ι κ :=
  ((t, fun i => coreEntry (ℓ i), fun i => coreEntry (-ℓ i), 0,
    coreEntry (d - realSlack ℓ)), 0)

theorem corePoint_mem (L : Axis κ →L[ℂ] (ι → ℂ)) (hs : realSlack ℓ ≤ d) (t : ℂ) :
    corePoint κ ℓ d t ∈ graphJoint L ℓ d := by
  refine (graphJoint_iff _).mpr ⟨?_, ?_, ?_, ?_⟩
  · change (fun i => coreEntry (ℓ i) * coreEntry (-ℓ i)) = L 0
    rw [map_zero]
    funext i
    rcases le_total (ℓ i) 0 with h | h
    · simp [coreEntry_zero h]
    · simp [coreEntry_zero (neg_nonpos.mpr h)]
  · simp [link, corePoint]
  · funext i
    change coordMoment (coreEntry (ℓ i)) - coordMoment (coreEntry (-ℓ i)) = ℓ i
    rw [coreEntry_moment, coreEntry_moment]
    rcases le_total (ℓ i) 0 with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
  · simp only [amount, corePoint, coreEntry_moment, max_eq_right (sub_nonneg.mpr hs),
      Pi.zero_apply, coordMoment_zero, Finset.sum_const_zero, add_zero]
    change realSlack ℓ + (d - realSlack ℓ) = d
    ring

theorem graph_fibre_nonempty_iff (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (d : ℝ) (t : ℂ) :
    (∃ x ∈ graphJoint L ℓ d, x.1.1 = t) ↔ realSlack ℓ ≤ d := by
  constructor
  · rintro ⟨x, hx, _⟩
    obtain ⟨_, _, hm, hd⟩ := (graphJoint_iff x).mp hx
    have h := realSlack_le_sum (a := fun i => coordMoment (x.1.2.1 i))
      (b := fun i => coordMoment (x.1.2.2.1 i)) (fun _ => coordMoment_nonneg _)
      (fun _ => coordMoment_nonneg _)
    change realSlack (balance x.1) ≤ _ at h
    rw [hm] at h
    rw [← hd, amount]
    exact h.trans ((le_add_of_nonneg_right (coordMoment_nonneg _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => coordMoment_nonneg _)))
  · exact fun h => ⟨_, corePoint_mem L h t, rfl⟩

/-- On an arrangement wall the corresponding difference has zero
derivative at the core point. At equality in the slack bound, keeping
all differences fixed forces the cutting velocity to be zero there. -/
theorem regular_of_core_rank {t : ℂ}
    (hr : Function.Surjective (fderiv ℝ (systemMap L) (corePoint κ ℓ d t))) :
    RegularLevel ℓ d := by
  have hz := coreEntry_zero (le_refl (0 : ℝ))
  constructor
  · by_contra! hs
    obtain ⟨u, hu⟩ := hr ((0, 0, 0, 1), 0)
    rw [systemMap_fderiv] at hu
    have hm := congrArg (fun v : Equations ι κ × ℂ => v.1.2.2.1) hu
    have hc := congrArg (fun v : Equations ι κ × ℂ => v.1.2.2.2) hu
    have hw (i : ι) : dot (coreEntry (-ℓ i)) (u.1.2.2.1 i) = 0 := by
      have hi := congrFun hm i
      change dot (coreEntry (ℓ i)) (u.1.2.1 i) - dot (coreEntry (-ℓ i)) (u.1.2.2.1 i) = 0 at hi
      rcases le_total (ℓ i) 0 with h | h
      · rw [← sub_eq_zero.mp hi, coreEntry_zero h]
        simp [dot]
      · rw [coreEntry_zero (neg_nonpos.mpr h)]
        simp [dot]
    change amountVelocity (corePoint κ ℓ d t).1 u.1 = 1 at hc
    simp only [amountVelocity, corePoint, hw, coreEntry_zero (sub_nonpos.mpr hs)] at hc
    simp [dot] at hc
  · intro i hi
    obtain ⟨u, hu⟩ := hr ((0, 0, fun _ => 1, 0), 0)
    rw [systemMap_fderiv] at hu
    have hm := congrFun (congrArg (fun v : Equations ι κ × ℂ => v.1.2.2.1) hu) i
    change dot (coreEntry (ℓ i)) (u.1.2.1 i) - dot (coreEntry (-ℓ i)) (u.1.2.2.1 i) = 1 at hm
    simp [hi, hz, dot] at hm

/-- At any one parameter, including zero, nonemptiness and full rank
at every point are equivalent to the two regularity inequalities. -/
theorem regularLevel_iff_rank (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (d : ℝ) (t : ℂ) :
    RegularLevel ℓ d ↔ (∃ x ∈ graphJoint L ℓ d, x.1.1 = t) ∧
      ∀ x ∈ graphJoint L ℓ d, x.1.1 = t → Function.Surjective (fderiv ℝ (systemMap L) x) := by
  constructor
  · intro h
    refine ⟨(graph_fibre_nonempty_iff L ℓ d t).mpr h.1.le, fun x hx _ => ?_⟩
    obtain ⟨hp, ht, hm⟩ := (graphJoint_iff x).mp hx
    exact joint_surjective h ⟨⟨x.2, hp, (link_zero_iff x).mp ht⟩, hm⟩ hp ht
  · rintro ⟨hne, hr⟩
    have hs := (graph_fibre_nonempty_iff L ℓ d t).mp hne
    exact regular_of_core_rank (hr _ (corePoint_mem L hs t) rfl)

/-- Checking rank only in the original fibre suffices for the entire
family, with no additional test in the central fibre. -/
theorem regularFamily_of_rank_at_one (hL : Function.Injective L)
    (hne : ∃ x ∈ graphJoint L ℓ d, x.1.1 = 1)
    (hr : ∀ x ∈ graphJoint L ℓ d, x.1.1 = 1 → Function.Surjective (fderiv ℝ (systemMap L) x)) :
    RegularFamily L ℓ d :=
  regularFamily hL ((regularLevel_iff_rank L ℓ d 1).mpr ⟨hne, hr⟩)

end Cutting.Degeneration.Transport

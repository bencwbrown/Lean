module

public import Cutting.Degeneration.RegularCriterion
public import Cutting.Degeneration.RegularTransport
public import Cutting.Degeneration.HorizontalMoments
import Mathlib.Tactic.Linarith

/-!
# A critical representative for each excluded residual value

Passing from all the balance equations to the residual moment map
restricts the allowed right hand sides to the image of U. To detect
rank loss we therefore need a direction in that image. On a wall
take any direction pairing nontrivially with the corresponding normal.
On the slack boundary take the direction towards a feasible point
of the base arrangement. At the extended core this would decrease
the cutting moment by at least the entire slack.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι κ σ : Type} [Fintype ι] [Fintype κ]
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {x : σ → ℝ}
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d t : ℝ}

theorem corePoint_levelAt (L : Axis κ →L[ℂ] (ι → ℂ))
    (hs : realSlack ℓ ≤ d) (t : ℝ) :
    (corePoint κ ℓ d t).1 ∈ levelAt L ℓ d t := by
  obtain ⟨hp,ht,hm⟩ := (graphJoint_iff _).mp (corePoint_mem L hs t)
  exact ⟨⟨⟨_,hp,(link_zero_iff _).mp ht⟩,hm⟩,rfl⟩

/-- With the auxiliary coordinate exhausted, every ambient velocity
pointing towards a feasible balance strictly decreases the cutting
moment whenever the slack is positive. -/
theorem corePoint_inward {s : ℂ} (hs : d ≤ realSlack ℓ)
    (v : Ambient ι κ)
    (hv : ∀ i, 0 ≤ ℓ i + fderiv ℝ balance (corePoint κ ℓ d s).1 v i) :
    fderiv ℝ amount (corePoint κ ℓ d s).1 v ≤ -realSlack ℓ := by
  have hw (i : ι) : dot (coreEntry (-ℓ i)) (v.2.2.1 i) ≤ -max 0 (-ℓ i) := by
    rcases le_total (ℓ i) 0 with hi | hi
    · have h := hv i
      rw [balance_fderiv] at h
      simp only [corePoint,coreEntry_zero hi] at h
      rw [show dot 0 (v.2.1 i) = 0 by simp [dot]] at h
      rw [max_eq_right (neg_nonneg.mpr hi)]
      linarith only [h]
    · simp [coreEntry_zero (neg_nonpos.mpr hi),max_eq_left (neg_nonpos.mpr hi),dot]
  rw [amount_fderiv]
  simp only [amountVelocity,corePoint,coreEntry_zero (sub_nonpos.mpr hs),Pi.zero_apply,
    show ∀ a, dot 0 a = 0 from fun a => by simp [dot],Finset.sum_const_zero,add_zero]
  rw [realSlack,← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => hw i

/-- Already the linearised real moment equations at the core point
detect both obstructions. No smoothness of the quotient is required. -/
theorem regularLevel_of_core_differential {s : ℂ} (hd : 0 < d)
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hnormal : ∀ i, ∃ v, U v i ≠ 0)
    (h : ∀ u : σ → ℝ, ∃ v : Ambient ι κ,
      fderiv ℝ amount (corePoint κ (fun i => U x i + (lam i : ℝ)) d s).1 v = 0 ∧
      fderiv ℝ balance (corePoint κ (fun i => U x i + (lam i : ℝ)) d s).1 v = U u) :
    RegularLevel (fun i => U x i + (lam i : ℝ)) d := by
  constructor
  · by_contra! hs
    obtain ⟨p,hp⟩ := hne
    obtain ⟨v,ha,hb⟩ := h (p-x)
    have hc := corePoint_inward (s := s) hs v (fun i => by
      rw [hb,map_sub,Pi.sub_apply]
      linarith only [hp i])
    linarith only [hc,ha,hd,hs]
  · intro i hi
    obtain ⟨u,hu⟩ := hnormal i
    obtain ⟨v,_,hb⟩ := h u
    apply hu
    rw [← hb,balance_fderiv]
    simp only [corePoint,hi,neg_zero,coreEntry_zero (le_refl (0 : ℝ))]
    simp [dot]

/-- Over any parameter, every attained value with surjective residual
differential at every representative passes both coordinate tests.
It suffices to retain the cutting moment constraint on velocities. -/
theorem regularLevel_of_residual_differential (hd : 0 < d)
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hnormal : ∀ i, ∃ v, U v i ≠ 0)
    (hx : realSlack (fun i => U x i + (lam i : ℝ)) ≤ d)
    (h : ∀ p : levelAt L (fun i => U x i + (lam i : ℝ)) d t,
      ∀ u : σ → ℝ, ∃ v : Ambient ι κ,
        fderiv ℝ amount p.val v = 0 ∧ fderiv ℝ balance p.val v = U u) :
    RegularLevel (fun i => U x i + (lam i : ℝ)) d :=
  regularLevel_of_core_differential (κ := κ) (s := t) hd hne hnormal
    (h ⟨_, corePoint_levelAt L hx t⟩)

end Cutting.Degeneration.Transport

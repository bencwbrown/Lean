module

public import Cutting.Degeneration.WallContinuation
public import Cutting.Degeneration.WallDependence
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Topology

/-!
# Reversing a trajectory over a compact interval

Continue the negative vector field from a prescribed target. Reading
the resulting curve backwards produces a preimage. Uniqueness then
identifies its forward trajectory with any chosen solution staying in
the same compact set.
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace Cutting.Degeneration.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f : E → E} {U K : Set E} {T : ℝ} {y : E}

/-- Every target admitting backward continuation has a preimage for
any forward solution operator on the trapping set. -/
theorem wall_reverse (ho : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hk : IsCompact K) (hs : K ⊆ U) (hT : 0 ≤ T) (hy : y ∈ K) {S : Set E}
    (keep : ∀ (p : ℝ → E) (D : Set ℝ), Convex ℝ D → 0 ∈ D → p 0 = y →
      MapsTo p D U → (∀ t ∈ D, HasDerivAt p (-(f (p t))) t) → (∀ t ∈ D ∩ Icc 0 T, p t ∈ K) ∧ (T ∈ D → p T ∈ S)) :
    ∃ x ∈ S, ∀ p : ℝ → E, p 0 = x → MapsTo p (Icc 0 T) K →
      (∀ t ∈ Icc 0 T, HasDerivAt p (f (p t)) t) → p T = y := by
  obtain ⟨D, q, _, hc, hz, ht, hq, hu, hd, hm⟩ :=
    wall_continue (f := fun x => -(f x)) ho (fun x hx => (hf x hx).neg)
      hk hs hT hy (fun p D hD hz h0 hu hd => (keep p D hD hz h0 hu hd).1)
  have hD : Icc 0 T ⊆ D := hc.ordConnected.out hz ht
  have hr (t : ℝ) (h : t ∈ Icc 0 T) : T - t ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr h.2, sub_le_self T h.1⟩
  let r : ℝ → E := fun t => q (T - t)
  have hrm : MapsTo r (Icc 0 T) K := fun t h => hm (hr t h)
  have hrd : ∀ t ∈ Icc 0 T, HasDerivAt r (f (r t)) t := by
    intro t h
    simpa only [r, neg_neg] using (hd (T - t) (hD (hr t h))).comp_const_sub T t
  have hx := (keep q D hc hz hq hu hd).2 ht
  refine ⟨r 0, by simpa only [r,sub_zero] using hx, ?_⟩
  intro p hp hpm hpd
  have he := wall_unique hf hk hs hT hpm hrm hpd hrd hp (right_mem_Icc.mpr hT)
  simpa only [r, sub_self, hq] using he

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.CutOrbit
public import Cutting.Degeneration.TransportCompact
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-!
# Compactness of the cut over a range of balances

The cutting equation bounds every w, U and y. A compact set of
balances then bounds all z. The same proof applies at every parameter,
including zero, and requires no nonvanishing conditions on the pairs.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)}

private theorem cutDisc_compact (r : ℝ) : IsCompact {z : ℂ | coordMoment z ≤ r} := by
  refine (isCompact_closedBall (0 : ℂ) (Real.sqrt (2 * r))).of_isClosed_subset
    (isClosed_le coordMoment_contDiff.continuous continuous_const) ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [← Complex.normSq_eq_norm_sq]
  change Complex.normSq z / 2 ≤ r at hz
  linarith

private theorem cut_entry_le {α : Type*} [Fintype α] (x : α → ℂ) (i : α) :
    coordMoment (x i) ≤ ∑ j, coordMoment (x j) :=
  Finset.single_le_sum (f := fun j => coordMoment (x j))
    (fun _ _ => coordMoment_nonneg _) (Finset.mem_univ i)

/-- Compactness simultaneously over compact sets of parameters and balances. -/
theorem cutStrip_compact (hL : Function.Injective L) {A : Set (ι → ℝ)}
    (hA : IsCompact A) (d : ℝ) {I : Set ℂ} (hI : IsCompact I) :
    IsCompact {p | p ∈ family L ∧ amount p = d ∧ p.1 ∈ I ∧ balance p ∈ A} := by
  have hm := coordMoment_contDiff.continuous
  have hb : Continuous (balance (ι := ι) (κ := κ)) := by
    unfold balance
    fun_prop
  have hd : Continuous (amount (ι := ι) (κ := κ)) := by
    unfold amount
    fun_prop
  obtain ⟨B,hB⟩ := hA.exists_bound_of_continuousOn continuous_id.continuousOn
  have hz := isCompact_univ_pi fun _ : ι => cutDisc_compact (B + d)
  have hw := isCompact_univ_pi fun _ : ι => cutDisc_compact d
  have hU := isCompact_univ_pi fun _ : κ => cutDisc_compact d
  refine (hI.prod (hz.prod (hw.prod (hU.prod (cutDisc_compact d))))).of_isClosed_subset
    ((family_closed hL).inter ((isClosed_eq hd continuous_const).inter
      ((hI.isClosed.preimage continuous_fst).inter (hA.isClosed.preimage hb)))) ?_
  intro p hp
  have hs : amount p = d := hp.2.1
  unfold amount at hs
  have hw0 : 0 ≤ ∑ i, coordMoment (p.2.2.1 i) :=
    Finset.sum_nonneg fun _ _ => coordMoment_nonneg _
  have hU0 : 0 ≤ ∑ j, coordMoment (p.2.2.2.1 j) :=
    Finset.sum_nonneg fun _ _ => coordMoment_nonneg _
  have hy0 := coordMoment_nonneg p.2.2.2.2
  have hi (i : ι) : coordMoment (p.2.2.1 i) ≤ d := by
    linarith [cut_entry_le p.2.2.1 i]
  refine ⟨hp.2.2.1, fun i _ => ?_, fun i _ => hi i, fun j _ => ?_, ?_⟩
  · have hle : balance p i ≤ B :=
      (le_abs_self _).trans ((norm_le_pi_norm (balance p) i).trans (hB _ hp.2.2.2))
    change coordMoment (p.2.1 i) - coordMoment (p.2.2.1 i) ≤ B at hle
    change coordMoment (p.2.1 i) ≤ B + d
    linarith [hi i]
  · change coordMoment (p.2.2.2.1 j) ≤ d
    linarith [cut_entry_le p.2.2.2.1 j]
  · change coordMoment p.2.2.2.2 ≤ d
    linarith

theorem cutLocus_compact (hL : Function.Injective L) {A : Set (ι → ℝ)}
    (hA : IsCompact A) (d s : ℝ) : IsCompact (cutLocus L A d s) := by
  have he : cutLocus L A d s =
      {p | p ∈ family L ∧ amount p = d ∧ p.1 ∈ ({(s : ℂ)} : Set ℂ) ∧ balance p ∈ A} := by
    ext p
    exact ⟨fun h => ⟨h.1.1.1,h.1.1.2.2,h.1.2,h.2⟩,
      fun h => ⟨⟨⟨h.1,rfl,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩⟩
  rw [he]
  exact cutStrip_compact hL hA d isCompact_singleton

/-- Only the part of the balances inside the slack budget has to be
compact. The original affine set of balances may itself be unbounded. -/
theorem cutLocus_compact_of_slack (hL : Function.Injective L) {A : Set (ι → ℝ)}
    {d : ℝ} (hA : IsCompact (A ∩ {ℓ | realSlack ℓ ≤ d})) (s : ℝ) :
    IsCompact (cutLocus L A d s) := by
  have he : cutLocus L A d s = cutLocus L (A ∩ {ℓ | realSlack ℓ ≤ d}) d s := by
    ext p
    refine ⟨fun h => ⟨h.1,h.2,?_⟩, fun h => ⟨h.1,h.2.1⟩⟩
    change realSlack (balance p) ≤ d
    rw [← h.1.1.2.2]
    refine (realSlack_le_sum (a := fun i => coordMoment (p.2.1 i))
      (b := fun i => coordMoment (p.2.2.1 i)) (fun _ => coordMoment_nonneg _)
      (fun _ => coordMoment_nonneg _)).trans ?_
    exact (le_add_of_nonneg_right (coordMoment_nonneg _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => coordMoment_nonneg _))
  rw [he]
  exact cutLocus_compact hL hA d s

end Cutting.Degeneration.Transport

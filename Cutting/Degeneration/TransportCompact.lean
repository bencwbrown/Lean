module

public import Cutting.Degeneration.PairSection
public import Cutting.Degeneration.TransportFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compactness on the real parameter segment

The decoder expresses the image and incidence conditions as closed
equations in the metric coordinates. The cutting equation bounds every
w, U and y entry. Fixing the balances then bounds the z entries.
The compactness argument itself requires no regularity or choice of signs.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : Axis κ →L[ℂ] (ι → ℂ)}

/-- The part of the joint level over the closed real interval [0,1]. -/
def segment (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (d : ℝ) : Set (Ambient ι κ) :=
  joint L ℓ d ∩ {a | a.1 ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1}

theorem family_closed (hL : Function.Injective L) : IsClosed (family L) := by
  obtain ⟨R, hR⟩ := decoder_exists hL
  have hp : Continuous (products (ι := ι) (κ := κ)) := products_smooth.continuous
  have hb : Continuous (fun a : Ambient ι κ => R (products a)) := R.continuous.comp hp
  have he : family L =
      {a : Ambient ι κ | products a = L (R (products a))} ∩
      {a | (1 - a.1) • (R (products a)).2 = a.1 • a.2.2.2.1} := by
    ext a
    exact ⟨fun ha => recover hR ha, fun ha => ⟨R (products a), ha.1, ha.2⟩⟩
  rw [he]
  exact (isClosed_eq hp (L.continuous.comp hb)).inter
    (isClosed_eq ((continuous_const.sub continuous_fst).smul hb.snd)
      (continuous_fst.smul (by fun_prop)))

theorem joint_closed (hL : Function.Injective L) (ℓ : ι → ℝ) (d : ℝ) :
    IsClosed (joint L ℓ d) := by
  have hm : Continuous coordMoment := coordMoment_contDiff.continuous
  have hb : Continuous (balance (ι := ι) (κ := κ)) := by
    unfold balance
    fun_prop
  have hc : Continuous (amount (ι := ι) (κ := κ)) := by
    unfold amount
    fun_prop
  exact (family_closed hL).inter
    ((isClosed_eq hb continuous_const).inter (isClosed_eq hc continuous_const))

private theorem sublevel_compact (r : ℝ) : IsCompact {z : ℂ | coordMoment z ≤ r} := by
  refine (isCompact_closedBall (0 : ℂ) (Real.sqrt (2 * r))).of_isClosed_subset
    (isClosed_le coordMoment_contDiff.continuous continuous_const) ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [← Complex.normSq_eq_norm_sq]
  change Complex.normSq z / 2 ≤ r at hz
  linarith

private theorem entry_le_total {α : Type*} [Fintype α] (x : α → ℂ) (i : α) :
    coordMoment (x i) ≤ ∑ j, coordMoment (x j) :=
  Finset.single_le_sum (f := fun j => coordMoment (x j))
    (fun _ _ => coordMoment_nonneg _) (Finset.mem_univ i)

/-- Compactness includes both endpoint fibres, even on the arrangement walls. -/
theorem segment_compact (hL : Function.Injective L) (ℓ : ι → ℝ) (d : ℝ) :
    IsCompact (segment L ℓ d) := by
  have ht : IsCompact (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hz := isCompact_univ_pi fun i : ι => sublevel_compact (ℓ i + d)
  have hw := isCompact_univ_pi fun _ : ι => sublevel_compact d
  have hU := isCompact_univ_pi fun _ : κ => sublevel_compact d
  refine (ht.prod (hz.prod (hw.prod (hU.prod (sublevel_compact d))))).of_isClosed_subset
    ((joint_closed hL ℓ d).inter (ht.isClosed.preimage continuous_fst)) ?_
  intro a ha
  have hs : amount a = d := ha.1.2.2
  unfold amount at hs
  have hw0 : 0 ≤ ∑ i, coordMoment (a.2.2.1 i) :=
    Finset.sum_nonneg fun _ _ => coordMoment_nonneg _
  have hU0 : 0 ≤ ∑ j, coordMoment (a.2.2.2.1 j) :=
    Finset.sum_nonneg fun _ _ => coordMoment_nonneg _
  have hy0 := coordMoment_nonneg a.2.2.2.2
  have hi (i : ι) : coordMoment (a.2.2.1 i) ≤ d := by
    linarith [entry_le_total a.2.2.1 i]
  refine ⟨ha.2, fun i _ => ?_, fun i _ => hi i, fun j _ => ?_, ?_⟩
  · have hb : coordMoment (a.2.1 i) - coordMoment (a.2.2.1 i) = ℓ i := congrFun ha.1.2.1 i
    change coordMoment (a.2.1 i) ≤ ℓ i + d
    linarith [hi i]
  · change coordMoment (a.2.2.2.1 j) ≤ d
    linarith [entry_le_total a.2.2.2.1 j]
  · change coordMoment a.2.2.2.2 ≤ d
    linarith

end Cutting.Degeneration.Transport

/-!
## A section through every fibre of the joint level

Set the axis and transverse coordinates to zero. Each pair can then
carry its prescribed balance with zero product. Its w moment is the
slack contribution, leaving the entire remaining budget for y.
-/

open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The section is complex smooth as an ambient map, with all entries
except the parameter constant. In particular it passes through τ = 0. -/
theorem joint_section (L : Axis κ →L[ℂ] (ι → ℂ)) {ℓ : ι → ℝ} {d : ℝ}
    (h : RegularLevel ℓ d) :
    ∃ p : ℂ → Ambient ι κ, ContDiff ℂ ∞ p ∧ ∀ t, p t ∈ joint L ℓ d ∧ (p t).1 = t := by
  let z := fun i => sectionZ (ℓ i) 1 0
  let w := fun i => sectionW (ℓ i) 1 0
  let y : ℂ := Real.sqrt (2 * (d - realSlack ℓ))
  have hm (i) : coordMoment (z i) - coordMoment (w i) = ℓ i :=
    section_moment (h.2 i) 1 0
  have hp (i) : z i * w i = 1 * (0 : ℂ) := section_product (h.2 i) 1 0
  have hw : (∑ i, coordMoment (w i)) = realSlack ℓ := by
    rw [← centralMoment_eq (c := fun _ => 1) (q := 0) hm hp, map_zero, centralMoment_zero]
  have hy : coordMoment y = d - realSlack ℓ := by
    unfold y
    rw [coordMoment, Complex.normSq_ofReal,
      Real.mul_self_sqrt (mul_pos zero_lt_two (sub_pos.mpr h.1)).le]
    ring
  refine ⟨fun t => (t, z, w, 0, y), contDiff_id.prodMk contDiff_const, fun t =>
    ⟨⟨⟨0, ?_, ?_⟩, funext hm, ?_⟩, rfl⟩⟩
  · rw [map_zero]
    funext i
    exact (hp i).trans (one_mul _)
  · change (1 - t) • (0 : κ → ℂ) = t • (0 : κ → ℂ)
    rw [smul_zero, smul_zero]
  · change (∑ i, coordMoment (w i)) + coordMoment y + (∑ _ : κ, coordMoment 0) = d
    rw [hw, hy]
    simp

theorem joint_parameter_surjective (L : Axis κ →L[ℂ] (ι → ℂ)) {ℓ : ι → ℝ} {d : ℝ}
    (h : RegularLevel ℓ d) :
    Function.Surjective (fun a : joint L ℓ d => a.val.1) := by
  obtain ⟨p, _, hp⟩ := joint_section L h
  exact fun t => ⟨⟨p t, (hp t).1⟩, (hp t).2⟩

end Cutting.Degeneration.Transport

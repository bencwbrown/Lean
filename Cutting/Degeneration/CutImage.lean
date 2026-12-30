module

public import Cutting.Degeneration.CutMoments
import Cutting.Degeneration.Image

/-!
# The moment image of the entire central cut

Every pair spends at least its contribution to the slack. Conversely,
the central product equation realises the remaining budget on the axis,
even when the balance lies on a wall. Passing to the quotient does not
change the image.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {c : ι → ℂ}

/-- The simplex bound holds before imposing the family equations. -/
theorem tailMoment_mem_simplex (p : Ambient ι κ) :
    tailMoment p ∈ momentSimplex (Option κ) (amount p - realSlack (balance p)) := by
  refine ⟨fun j => ?_, ?_⟩
  · cases j <;> exact coordMoment_nonneg _
  · have hs := realSlack_le_sum (a := fun i => coordMoment (p.2.1 i))
      (b := fun i => coordMoment (p.2.2.1 i)) (fun _ => coordMoment_nonneg _)
      (fun _ => coordMoment_nonneg _)
    rw [Fintype.sum_option, le_sub_iff_add_le', amount, add_assoc]
    exact add_le_add_left hs _

/-- The full central image, including the outer face and every
arrangement wall. There is no freeness requirement on the subgroup. -/
theorem cutMomentMap_range [Nonempty ι] (A : Set (ι → ℝ)) (d : ℝ)
    (K : Subgroup (ι → Circle)) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) :
    Set.range (cutMomentMap L A d K) =
      {p | p.1 ∈ A ∧ p.2 ∈ momentSimplex (Option κ) (d - realSlack p.1)} := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := cutMk_surjective K a
    rw [cutMomentMap_mk]
    have hs := tailMoment_mem_simplex x.val
    rw [x.property.1.1.2.2] at hs
    exact ⟨x.property.2, hs⟩
  · obtain ⟨ℓ,m⟩ := p
    rintro ⟨hA, hn, hs⟩
    change (∑ j, m j) ≤ d - realSlack ℓ at hs
    rw [Fintype.sum_option] at hs
    obtain ⟨z,w,q,y,U,hm,hp,hd,hy,hu⟩ :=
      (central_image_iff ℓ hc d (m none) (fun j => m (some j))).mpr
        ⟨hn none, fun j => hn (some j), hs⟩
    let x : Ambient ι κ := (0,z,w,U,y)
    have hb : balance x = ℓ := funext hm
    have hx : x ∈ family L := by
      refine ⟨(q,0), ?_, ?_⟩
      · have he : (q, (0 : κ → ℂ)) = q • (1, (0 : κ → ℂ)) := by simp
        rw [he, map_smul, haxis]
        exact funext fun i => (hp i).trans (mul_comm _ _)
      · simp only [x, smul_zero, zero_smul]
    have hx' : x ∈ cutLocus L A d 0 :=
      ⟨⟨⟨hx,rfl,hd⟩,Complex.ofReal_zero.symm⟩, hb.symm ▸ hA⟩
    refine ⟨cutMk K ⟨x,hx'⟩, Prod.ext hb (funext fun j => ?_)⟩
    cases j with
    | none => exact hy
    | some j => exact hu j

end Cutting.Degeneration.Transport

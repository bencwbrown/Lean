module

public import Cutting.Degeneration.WallCriterion

/-!
# The rank test in the original pair coordinates

Take any surjection π whose kernel is the image of the chosen axis map.
Then the original complex moment equation is π(zw) = 0. Its rank on
the part retained by the cut detects precisely the rows needed for
positive-time transport, including simultaneous zeros.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Cutting.Hypertoric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The original complex moment map before introducing the graph. -/
def productMoment (π : (ι → ℂ) →L[ℂ] E) (p : (ι → ℂ) × (ι → ℂ)) : E :=
  π (fun i => p.1 i * p.2 i)

theorem productMoment_fderiv (π : (ι → ℂ) →L[ℂ] E) (p v : (ι → ℂ) × (ι → ℂ)) :
    fderiv ℂ (productMoment π) p v = π (fun i => p.1 i * v.2 i + p.2 i * v.1 i) := by
  have h := hasFDerivAt_id (𝕜 := ℂ) p
  have hz := hasFDerivAt_pi'.mp h.fst
  have hw := hasFDerivAt_pi'.mp h.snd
  have hp := hasFDerivAt_pi.mpr fun i => (hz i).mul (hw i)
  erw [(π.hasFDerivAt.comp p hp).fderiv]
  rfl

variable {L : Axis κ →L[ℂ] (ι → ℂ)} {π : (ι → ℂ) →L[ℂ] E}

/-- Above any nonzero parameter the extra graph equations do not affect
the test. The argument works at any ambient point. -/
theorem wallD_iff_product (hπ : Function.Surjective π)
    (hker : LinearMap.ker π.toLinearMap = LinearMap.range L.toLinearMap)
    {x : Graph ι κ} (ht : x.1.1 ≠ 0) :
    Function.Surjective (wallD L x) ↔
      Function.Surjective (fderiv ℂ (productMoment π) (x.1.2.1, x.1.2.2.1)) := by
  constructor
  · intro h e
    obtain ⟨y,rfl⟩ := hπ e
    obtain ⟨V,hV⟩ := h (y,0)
    rw [wallD_apply] at hV
    have h0 : π (L V.2) = 0 := by
      change L V.2 ∈ LinearMap.ker π.toLinearMap
      rw [hker]
      exact ⟨V.2,rfl⟩
    refine ⟨(V.1.2.1,V.1.2.2.1),?_⟩
    rw [productMoment_fderiv]
    have he := congrArg π (congrArg Prod.fst hV)
    dsimp only at he
    rw [map_sub,h0,sub_zero] at he
    exact he
  · rintro h ⟨y,u⟩
    obtain ⟨v,hv⟩ := h (π y)
    rw [productMoment_fderiv] at hv
    let w := fun i => x.1.2.1 i * v.2 i + x.1.2.2.1 i * v.1 i
    have hw : w - y ∈ LinearMap.range L.toLinearMap := by
      rw [← hker]
      change π (w - y) = 0
      exact (map_sub π w y).trans (sub_eq_zero.mpr hv)
    obtain ⟨b,hb⟩ := hw
    let U := (x.1.1)⁻¹ • (b.2 - u) - b.2
    refine ⟨((0,v.1,v.2,U,0),b),?_⟩
    rw [wallD_apply]
    refine Prod.ext ?_ ?_
    · change w - L b = y
      change L b = w - y at hb
      rw [hb,sub_sub_cancel]
    · change b.2 - (x.1.1 • (b.2 + U) + (0 : ℂ) • (x.2.2 + x.1.2.2.2.1)) = u
      rw [zero_smul, add_zero, show b.2 + U = (x.1.1)⁻¹ • (b.2 - u) by
        rw [add_comm]; exact sub_add_cancel _ _, smul_inv_smul₀ ht, sub_sub_cancel]

/-- Testing the complex moment map uses only z,w, their real balances,
and the upper bound on the sum of w-moments imposed by the cut. -/
theorem wallRank_iff_product (hπ : Function.Surjective π)
    (hker : LinearMap.ker π.toLinearMap = LinearMap.range L.toLinearMap)
    (A : Set (ι → ℝ)) (d : ℝ) :
    WallRank L (A ∩ {ℓ | realSlack ℓ ≤ d}) ↔
      ∀ z w : ι → ℂ, productMoment π (z,w) = 0 →
        (fun i => coordMoment (z i) - coordMoment (w i)) ∈ A →
        (∑ i, coordMoment (w i)) ≤ d →
        Function.Surjective (fderiv ℂ (productMoment π) (z,w)) := by
  constructor
  · intro h z w _ hm hs
    let x : Graph ι κ := ((1,z,w,0,0),0)
    have ht : x.1.1 ≠ 0 := one_ne_zero
    apply (wallD_iff_product hπ hker ht).mp
    apply wallD_surjective (x := x) h ⟨hm,?_⟩ ht
    exact (realSlack_le_sum (a := fun i => coordMoment (z i))
      (b := fun i => coordMoment (w i)) (fun _ => coordMoment_nonneg _)
      (fun _ => coordMoment_nonneg _)).trans hs
  · intro h
    rw [wallRank_iff_rank_at_one]
    intro x hx he
    have ht : x.1.1 ≠ 0 := by simp [hx.1.2]
    apply (wallD_iff_product hπ hker ht).mpr
    apply h _ _ _ hx.2
    · rw [← hx.1.1.2.2]
      exact (le_add_of_nonneg_right (coordMoment_nonneg _)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => coordMoment_nonneg _))
    · change products x.1 ∈ LinearMap.ker π.toLinearMap
      rw [hker]
      exact ⟨x.2, (sub_eq_zero.mp (congrArg Prod.fst he)).symm⟩

end Cutting.Degeneration.Transport


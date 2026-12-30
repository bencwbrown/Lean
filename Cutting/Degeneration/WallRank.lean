module

public import Cutting.Degeneration.WallEquations

/-!
# Full rank of the family equations at positive time

The axis coordinate absorbs any requested first-equation errors at
a simultaneous zero. Elsewhere divide by a nonzero pair entry.
Finally the coefficient of U in the graph equation is −τ, so we can
prescribe the remaining errors and the parameter velocity independently.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {L : Axis κ →L[ℂ] (ι → ℂ)} {x V : Graph ι κ} {A : Set (ι → ℝ)}

/-- On the collection of hyperplanes through each allowed balance,
the corresponding rows of the complex axis map are independent. -/
def WallRank (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) : Prop :=
  ∀ ℓ ∈ A, ∀ y : ι → ℂ, ∃ b, ∀ i, ℓ i = 0 → L b i = y i

theorem wallD_vertical (hL : Function.Injective L) (hV : V.1 = 0)
    (hD : wallD L x V = 0) : V = 0 := by
  have he := congrArg Prod.fst hD
  rw [wallD_apply, hV] at he
  refine Prod.ext hV (hL ?_)
  funext i
  simpa using congrFun he i

/-- Parameter velocity one can be lifted even without any row
independence, by changing U alone. -/
theorem wallD_lift (L : Axis κ →L[ℂ] (ι → ℂ)) (ht : x.1.1 ≠ 0) :
    ∃ V, wallD L x V = 0 ∧ V.1.1 = 1 := by
  let U := (x.1.1)⁻¹ • (-(x.2.2 + x.1.2.2.2.1))
  refine ⟨((1,0,0,U,0),0),?_,rfl⟩
  rw [wallD_apply]
  simp [U, smul_inv_smul₀ ht]
  rfl

theorem wallD_surjective (h : WallRank L A) (hx : balance x.1 ∈ A)
    (ht : x.1.1 ≠ 0) : Function.Surjective (wallD L x) := by
  rintro ⟨y,u⟩
  obtain ⟨b,hb⟩ := h _ hx (-y)
  have hp (i : ι) : ∃ z w : ℂ,
      x.1.2.1 i * w + x.1.2.2.1 i * z = y i + L b i := by
    by_cases hz : x.1.2.1 i = 0
    · by_cases hw : x.1.2.2.1 i = 0
      · have he : balance x.1 i = 0 := by simp [balance,hz,hw]
        exact ⟨0,0,by simp [hb i he]⟩
      · exact ⟨(y i + L b i) / x.1.2.2.1 i,0, by rw [mul_zero, zero_add, mul_div_cancel₀ _ hw]⟩
    · exact ⟨0,(y i + L b i) / x.1.2.1 i, by rw [mul_zero, add_zero, mul_div_cancel₀ _ hz]⟩
  choose z w hw using hp
  let U := (x.1.1)⁻¹ • (b.2 - u) - b.2
  refine ⟨((0,z,w,U,0),b),?_⟩
  rw [wallD_apply]
  refine Prod.ext ?_ ?_
  · funext i
    exact sub_eq_iff_eq_add.mpr (hw i)
  · change b.2 - (x.1.1 • (b.2 + U) + (0 : ℂ) • (x.2.2 + x.1.2.2.2.1)) = u
    rw [zero_smul, add_zero, show b.2 + U = (x.1.1)⁻¹ • (b.2 - u) by
      rw [add_comm]; exact sub_add_cancel _ _, smul_inv_smul₀ ht,
        sub_sub_cancel]

end Cutting.Degeneration.Transport


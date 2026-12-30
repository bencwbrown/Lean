module

public import Cutting.Degeneration.RegularNormal

/-!
# Ambient charts for an affine slice

The equations defining the slice form a submersion at the chosen
point. In local submersion coordinates the slice is obtained by
holding the first component fixed. The second component is the chart.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem slice_coordinates (F : E → H) (p : E) (hs : ContDiff ℝ ∞ F)
    (ho : Function.Surjective (fderiv ℝ F p)) :
    let T := (fderiv ℝ F p).ker
    ∃ (V : Set E) (D : Set T) (f : E → T) (k : T → E),
      IsOpen V ∧ p ∈ V ∧ IsOpen D ∧ ContDiffOn ℝ ∞ f V ∧ ContDiffOn ℝ ∞ k D ∧
      Set.MapsTo f (V ∩ {x | F x = F p}) D ∧
      Set.MapsTo k D (V ∩ {x | F x = F p}) ∧
      Set.LeftInvOn k f (V ∩ {x | F x = F p}) ∧ Set.RightInvOn k f D := by
  intro T
  obtain ⟨φ,hp,hφ,hf,hk⟩ := regularNormal hs p ho
  let i := fun t : T => (F p,t)
  have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
  have he (x : E) (hx : x ∈ φ.source) (h : F x = F p) : i (φ x).2 = φ x :=
    Prod.ext (h.symm.trans (hφ x hx).symm) rfl
  refine ⟨φ.source,i ⁻¹' φ.target,fun x => (φ x).2,φ.symm ∘ i,
    φ.open_source,hp,φ.open_target.preimage hi.continuous,hf.snd,
    hk.comp hi.contDiffOn (fun _ h => h),?_,?_,?_,?_⟩
  · rintro x ⟨hx,h⟩
    change i (φ x).2 ∈ φ.target
    rw [he x hx h]
    exact φ.map_source hx
  · intro t ht
    have h : i t ∈ φ.target := ht
    refine ⟨φ.map_target h,?_⟩
    change F (φ.symm (i t)) = F p
    rw [← hφ _ (φ.map_target h),φ.right_inv h]
  · rintro x ⟨hx,h⟩
    change φ.symm (i (φ x).2) = x
    rw [he x hx h,φ.left_inv hx]
  · intro t ht
    change (φ (φ.symm (i t))).2 = t
    rw [φ.right_inv ht]

end Cutting.Degeneration.Transport

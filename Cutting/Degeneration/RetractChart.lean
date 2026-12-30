module

public import Cutting.Degeneration.RegularNormal
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# A chart for the image of a local smooth retraction

At a fixed point let P be the derivative of the retraction r. It
is a projection. The new ambient coordinates retain P(r y) and
use the component of y − r y in ker P as the transverse variable.
Their derivative is the identity. In these coordinates fixing r is
exactly the condition of belonging to the range of P.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A local inverse whose domain is small enough for the conjugacy
with r to hold and whose inverse is smooth on the entire target. -/
private theorem retract_inverse {r φ : E → E} {x : E}
    (hr : ContinuousAt r x) (hx : r x = x)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y)
    (hd : HasFDerivAt φ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x)
    {P : E →L[ℝ] E} (he : ∀ᶠ y in 𝓝 x, φ (r y) = P (φ y)) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧ (e : E → E) = φ ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, P (φ y) = φ y → r y = y := by
  have := FiniteDimensional.completeSpace ℝ E
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h := hf.self_of_nhds
  let a := h.toOpenPartialHomeomorph φ hd hn
  have ha : x ∈ a.source := h.mem_toOpenPartialHomeomorph_source hd hn
  have hi : ∀ᶠ y in 𝓝 x, (fderiv ℝ φ y).IsInvertible := by
    have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ φ) x := h.fderiv_right (by simp)
    have h₂ : (fderiv ℝ φ x).IsInvertible := ⟨_,hd.fderiv.symm⟩
    exact h₁.continuousAt.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem h₂)
  have hs : ∀ᶠ y in 𝓝 x, r y ∈ a.source :=
    hr.eventually (a.open_source.eventually_mem (by rwa [hx]))
  obtain ⟨U,hU,ho,hb⟩ := mem_nhds_iff.mp (hf.and (hi.and (hs.and he)))
  let e := a.restrOpen U ho
  refine ⟨e,⟨ha,hb⟩,rfl,?_,?_⟩
  · intro z hz
    obtain ⟨hf',⟨B,hB⟩,_⟩ := hU (e.map_target hz).2
    have hB' : HasFDerivAt φ (B : E →L[ℝ] E) (e.symm z) := by
      rw [hB]
      exact (hf'.differentiableAt hn).hasFDerivAt
    exact (e.contDiffAt_symm hz hB' hf').contDiffWithinAt
  intro y hy hP
  obtain ⟨hs',he'⟩ := (hU hy.2).2.2
  exact a.injOn hs' hy.1 (he'.trans hP)

/-- The fixed locus has local coordinates in the range of the
derivative. The forward map extends linearly to the ambient space. -/
theorem retract_chart (r : E → E) (x : E)
    (hr : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y) (hx : r x = x)
    (hid : ∀ᶠ y in 𝓝 x, r (r y) = r y) :
    let T := LinearMap.range (fderiv ℝ r x).toLinearMap
    ∃ (U : Set E) (D : Set T) (f : E → T) (k : T → E),
      IsOpen U ∧ x ∈ U ∧ IsOpen D ∧ ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ k D ∧
      MapsTo f (U ∩ {z | r z = z}) D ∧ MapsTo k D (U ∩ {z | r z = z}) ∧
      LeftInvOn k f (U ∩ {z | r z = z}) ∧ RightInvOn k f D := by
  intro T
  let P := fderiv ℝ r x
  have hd : HasFDerivAt r P x := (hr.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt r P (r x) := by rwa [hx]
  have hPP (v) : P (P v) = P v :=
    DFunLike.congr_fun ((hd'.comp x hd).unique (hd.congr_of_eventuallyEq hid)) v
  let φ := fun y => P (r y) + ((y - r y) - P (y - r y))
  have hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y := by
    filter_upwards [hr] with y hy
    have h := contDiffAt_id.sub hy
    exact (P.contDiff.contDiffAt.comp y hy).add (h.sub (P.contDiff.contDiffAt.comp y h))
  have hφ : HasFDerivAt φ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub hd
    have h' := (P.hasFDerivAt.comp x hd).add (h.sub (P.hasFDerivAt.comp x h))
    let Q := ContinuousLinearMap.id ℝ E - P
    have ha : (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) = P.comp P + (Q - P.comp Q) := by
      ext v
      change v = P (P v) + ((v - P v) - P (v - P v))
      rw [map_sub,hPP,sub_self,sub_zero,add_sub_cancel]
    rw [ha]
    exact h'
  have hfix (y : E) (hy : r y = y) : φ y = P y := by simp [φ,hy]
  have he : ∀ᶠ y in 𝓝 x, φ (r y) = P (φ y) := by
    filter_upwards [hid] with y hy
    rw [hfix _ hy]
    unfold φ
    rw [map_add,hPP,map_sub P (y - r y),hPP,sub_self,add_zero]
  obtain ⟨e,ha,hf',hg,hs⟩ := retract_inverse hd.continuousAt hx hf hφ he
  let i := T.subtypeL
  let f : E →L[ℝ] T := P.toLinearMap.rangeRestrict.toContinuousLinearMap
  let k := e.symm ∘ i
  have hfi (y) (hy : r y = y) : i (f y) = e y := by
    rw [hf']
    exact (hfix y hy).symm
  have hk (z) (hz : i z ∈ e.target) : r (k z) = k z := by
    apply hs _ (e.map_target hz)
    have hk' : φ (k z) = i z := (congrFun hf' (k z)).symm.trans (e.right_inv hz)
    change P (φ (k z)) = φ (k z)
    rw [hk']
    obtain ⟨v,hv⟩ := z.property
    change P v = i z at hv
    rw [← hv,hPP]
  refine ⟨e.source,i ⁻¹' e.target,f,k,e.open_source,ha,e.open_target.preimage i.continuous,
    f.contDiff.contDiffOn,hg.comp i.contDiff.contDiffOn (fun _ h => h),?_,?_,?_,?_⟩
  · intro y hy
    change i (f y) ∈ e.target
    rw [hfi y hy.2]
    exact e.map_source hy.1
  · intro z hz
    exact ⟨e.map_target hz,hk z hz⟩
  · intro y hy
    change e.symm (i (f y)) = y
    rw [hfi y hy.2,e.left_inv hy.1]
  intro z hz
  exact Subtype.ext ((hfi _ (hk z hz)).trans (e.right_inv hz))

end Cutting.Degeneration.Transport

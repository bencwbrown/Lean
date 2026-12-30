module

public import Cutting.Degeneration.PairTangent
public import Cutting.Degeneration.PairSection
public import Cutting.Degeneration.RadialSymplectic

/-!
# Reduction by the pair circles at a fixed regular residual value

A global smooth section gives the q-coordinate. The tangent calculation
below works for all lifts of two tangent vectors, so in particular for the
derivatives of any differentiable section. No angle is needed at q = 0.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration

variable {ι : Type*} [Fintype ι] {ℓ : ι → ℝ} {c : ι → ℂ}

omit [Fintype ι] in
/-- Every point of the pair level has a unique phase vector relative
to the section, even if some z or w entries vanish. -/
theorem pair_level_orbit (hl : ∀ i, ℓ i ≠ 0) {q : ℂ} {z w : ι → ℂ}
    (hm : ∀ i, coordMoment (z i) - coordMoment (w i) = ℓ i)
    (hp : ∀ i, z i * w i = c i * q) :
    ∃! γ : ι → ℂ, ∀ i, Complex.normSq (γ i) = 1 ∧
      z i = γ i * sectionZ (ℓ i) (c i) q ∧ w i = (γ i)⁻¹ * sectionW (ℓ i) (c i) q := by
  choose γ hγ using fun i => (section_orbit (hl i) (hm i) (hp i)).exists
  exact ⟨γ, hγ, fun δ hδ => funext fun i =>
    (section_orbit (hl i) (hm i) (hp i)).unique (hδ i) (hγ i)⟩

/-- On the pair level the sum of the standard forms only sees the
projected vectors. Vertical directions therefore pair to zero. -/
theorem reducedForm_lifts (hl : ∀ i, ℓ i ≠ 0) {q : ℂ} {z w : ι → ℂ}
    (hm : ∀ i, coordMoment (z i) - coordMoment (w i) = ℓ i)
    (hp : ∀ i, z i * w i = c i * q) (v : Fin 2 → ℂ) (a b : ι → Fin 2 → ℂ)
    (h : ∀ i j, PairTangent (z i) (w i) (c i) (v j) (a i j) (b i j)) :
    (∑ i, (standardForm (z i) (a i) + standardForm (w i) (b i))) = reducedForm ℓ c q v := by
  rw [reducedForm_apply, areaDerivative, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [standardForm_apply, standardForm_apply, ← mul_add,
    pair_det_reduction (hl i) (hm i) (hp i) (h i 0) (h i 1)]
  ring

/-- The ambient sum pulled back by the maps q ↦ (zᵢ(q),wᵢ(q)). -/
def pairSectionForm (z w : ι → ℂ → ℂ) (q : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ i, ((standardForm (z i q)).compContinuousLinearMap (fderiv ℝ (z i) q) +
    (standardForm (w i q)).compContinuousLinearMap (fderiv ℝ (w i) q))

/-- The formula is independent of the differentiable choice of representatives. -/
theorem pairSectionForm_eq (hl : ∀ i, ℓ i ≠ 0) {z w : ι → ℂ → ℂ}
    (hz : ∀ i, Differentiable ℝ (z i)) (hw : ∀ i, Differentiable ℝ (w i))
    (hm : ∀ i x, coordMoment (z i x) - coordMoment (w i x) = ℓ i)
    (hp : ∀ i x, z i x * w i x = c i * x) :
    pairSectionForm z w = reducedForm ℓ c := by
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  rw [pairSectionForm, sum_apply]
  exact reducedForm_lifts hl (fun i => hm i q) (fun i => hp i q) v
    (fun i => fderiv ℝ (z i) q ∘ v) (fun i => fderiv ℝ (w i) q ∘ v)
    (fun i j => pairTangent_of_section (hz i q) (hw i q) (hm i) (hp i) (v j))

/-- Sum of the ambient pullbacks for the global positive-entry section. -/
def centralPairForm (ℓ : ι → ℝ) (c : ι → ℂ) :=
  pairSectionForm (fun i => sectionZ (ℓ i) (c i)) (fun i => sectionW (ℓ i) (c i))

theorem centralPairForm_eq (hl : ∀ i, ℓ i ≠ 0) (c : ι → ℂ) :
    centralPairForm ℓ c = reducedForm ℓ c :=
  pairSectionForm_eq hl
    (fun i => (sectionZ_contDiff (hl i) _).differentiable (by simp))
    (fun i => (sectionW_contDiff (hl i) _).differentiable (by simp))
    (fun i => section_moment (hl i) _) (fun i => section_product (hl i) _)

end Cutting.Degeneration

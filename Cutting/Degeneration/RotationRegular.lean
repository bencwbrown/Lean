module

public import Cutting.Degeneration.HyperRegular

/-!
# The cutting circle at a regular level

The fibre rotation moment Φ is constant on K-orbits. Its differential
on the hyperkähler level can be tested before dividing by K. Cutting
adds the coordinate y. When y is nonzero its radial direction supplies
any missing cutting velocity. At y = 0 one must use exactly the assumed
regularity of Φ on the original hyperkähler level.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι]
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {d : ℝ}

/-- The fibre rotation moment on the original cotangent space. -/
def fibreRotationMoment (p : (ι → ℂ) × (ι → ℂ)) : ℝ :=
  ∑ i, coordMoment (p.2 i)

theorem fibreRotationMoment_smooth :
    ContDiff ℝ ∞ (fibreRotationMoment (ι := ι)) := by
  unfold fibreRotationMoment
  exact ContDiff.sum fun i _ => coordMoment_contDiff.comp (by fun_prop)

theorem fibreRotationMoment_fderiv (p v : (ι → ℂ) × (ι → ℂ)) :
    fderiv ℝ fibreRotationMoment p v = ∑ i, dot (p.2 i) (v.2 i) := by
  have hw := hasFDerivAt_pi'.mp (hasFDerivAt_id (𝕜 := ℝ) p).snd
  have hd := coordMoment_contDiff.differentiable (by simp)
  have he := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hd _).hasFDerivAt.comp p (hw i)
  erw [he.fderiv]
  simp only [sum_apply,ContinuousLinearMap.comp_apply,coordMoment_dot]
  rfl

/-- Test the differential of Φ on the kernel of the hyperkähler
differential at each representative on the specified level. -/
def RotationRegular (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) (d : ℝ) : Prop :=
  ∀ p, hyperMoment U p = (U.range.mkQ (fun i => (lam i : ℝ)), 0, 0) →
    fibreRotationMoment p = d →
    ∀ r : ℝ, ∃ v, fderiv ℝ (hyperMoment U) p v = 0 ∧
      fderiv ℝ fibreRotationMoment p v = r

/-- The joint equations on the cotangent space times the cutting line. -/
def combinedCutMoment (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (p : ((ι → ℂ) × (ι → ℂ)) × ℂ) :=
  (hyperMoment U p.1, fibreRotationMoment p.1 + coordMoment p.2)

def CombinedCutRegular (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) (d : ℝ) : Prop :=
  ∀ p, combinedCutMoment U p = ((U.range.mkQ (fun i => (lam i : ℝ)), 0, 0), d) →
    Function.Surjective (fderiv ℝ (combinedCutMoment U) p)

theorem combinedCutMoment_fderiv (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (p v : ((ι → ℂ) × (ι → ℂ)) × ℂ) :
    fderiv ℝ (combinedCutMoment U) p v =
      (fderiv ℝ (hyperMoment U) p.1 v.1,
        fderiv ℝ fibreRotationMoment p.1 v.1 + fderiv ℝ coordMoment p.2 v.2) := by
  let _ : IsClosed (U.range : Set (ι → ℝ)) := U.range.isClosed_of_finiteDimensional
  have h := hasFDerivAt_id (𝕜 := ℝ) p
  have hh := hyperMoment_differentiable U
  have hr := fibreRotationMoment_smooth (ι := ι) |>.differentiable (by simp)
  have hc := coordMoment_contDiff.differentiable (by simp)
  have he := ((hh p.1).hasFDerivAt.comp p h.fst).prodMk
    (((hr p.1).hasFDerivAt.comp p h.fst).add ((hc p.2).hasFDerivAt.comp p h.snd))
  exact DFunLike.congr_fun he.fderiv v

theorem CombinedCutRegular.rotation (h : CombinedCutRegular U lam d) :
    RotationRegular U lam d := by
  intro p hp hd r
  obtain ⟨v,hv⟩ := h (p,0) (by simp [combinedCutMoment,hp,hd,coordMoment_zero]) (0,r)
  rw [combinedCutMoment_fderiv] at hv
  refine ⟨v.1,congrArg Prod.fst hv,?_⟩
  simpa [coordMoment_dot,dot] using congrArg Prod.snd hv

/-- No freeness assumption and no restriction to an outer chamber
is needed to pass between the two regular value tests. -/
theorem combinedCutRegular_iff (hh : HyperRegular U lam) :
    CombinedCutRegular U lam d ↔ RotationRegular U lam d := by
  refine ⟨CombinedCutRegular.rotation,?_⟩
  rintro h ⟨p,y⟩ hp ⟨m,r⟩
  change (hyperMoment U p, fibreRotationMoment p + coordMoment y) = _ at hp
  obtain ⟨hm,hd⟩ := Prod.mk.inj hp
  obtain ⟨v,hv⟩ := hh p hm m
  let a := r - fderiv ℝ fibreRotationMoment p v
  by_cases hy : y = 0
  · subst y
    rw [coordMoment_zero,add_zero] at hd
    obtain ⟨w,hw,hw'⟩ := h p hm hd a
    refine ⟨(v+w,0),?_⟩
    rw [combinedCutMoment_fderiv]
    simp [map_add,hv,hw,hw',a]
  · refine ⟨(v,(a / Complex.normSq y) • y),?_⟩
    rw [combinedCutMoment_fderiv]
    simp only [hv,map_smul,smul_eq_mul,coordMoment_dot,dot_self,
      div_mul_cancel₀ _ (Complex.normSq_pos.mpr hy).ne']
    simp [a]

end Cutting.Degeneration.Transport

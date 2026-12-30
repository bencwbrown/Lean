module

public import Cutting.Degeneration.OriginalBalance
public import Cutting.Degeneration.HyperDual
import Mathlib.Tactic.Ring

/-!
# Differentials on the tangent quotients of Part II

We use the tangent space in a local orbifold chart, before the finite
isotropy acts. First restrict to the kernel of the level differential,
then divide by the infinitesimal compact orbits. Surjectivity on this
quotient can be tested by lifting target velocities to that kernel.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

section Descent

variable {E F I : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (S : Submodule ℝ E) (V : I → E) (B : E →ₗ[ℝ] F)

def verticalSpace : Submodule ℝ S :=
  (Submodule.span ℝ (Set.range V)).comap S.subtype

/-- The linear map on the quotient of the constrained velocities. -/
def orbitDifferential (h : ∀ i, B (V i) = 0) :
    (S ⧸ verticalSpace S V) →ₗ[ℝ] F :=
  (verticalSpace S V).liftQ (B.comp S.subtype) (by
    have he : Submodule.span ℝ (Set.range V) ≤ LinearMap.ker B :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
    exact fun _ hv => he hv)

theorem orbitDifferential_onto_iff (h : ∀ i, B (V i) = 0) :
    Function.Surjective (orbitDifferential S V B h) ↔ ∀ u, ∃ v ∈ S, B v = u := by
  constructor
  · intro ho u
    obtain ⟨w,hw⟩ := ho u
    obtain ⟨v,rfl⟩ := (verticalSpace S V).mkQ_surjective w
    exact ⟨v.val,v.property,hw⟩
  · intro ho u
    obtain ⟨v,hv,hb⟩ := ho u
    exact ⟨(verticalSpace S V).mkQ ⟨v,hv⟩,hb⟩

end Descent

variable {ι σ : Type} [Fintype ι]
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- Use angular velocities in radians. The change from period-one coordinates
scales the generators by a common nonzero factor and preserves their span. -/
def hyperVertical (p : (ι → ℂ) × (ι → ℂ)) (r : hyperLie U) : (ι → ℂ) × (ι → ℂ) :=
  (fun i => Complex.I * (r.val i : ℂ) * p.1 i,
   fun i => Complex.I * ((-r.val i : ℝ) : ℂ) * p.2 i)

def originalVertical (p : ((ι → ℂ) × (ι → ℂ)) × ℂ) (a : hyperLie U × ℝ) :
    ((ι → ℂ) × (ι → ℂ)) × ℂ :=
  ((fun i => Complex.I * (a.1.val i : ℂ) * p.1.1 i,
    fun i => Complex.I * ((a.2 - a.1.val i : ℝ) : ℂ) * p.1.2 i),
    Complex.I * (a.2 : ℂ) * p.2)

private theorem dot_angle (z : ℂ) (r : ℝ) :
    dot z (Complex.I * (r : ℂ) * z) = 0 := by
  simp [dot]
  ring

theorem hyperVertical_tangent (p : (ι → ℂ) × (ι → ℂ)) (r : hyperLie U) :
    fderiv ℝ (hyperMoment U) p (hyperVertical p r) = 0 := by
  have he (i : ι) : p.2 i * (hyperVertical p r).1 i + p.1 i * (hyperVertical p r).2 i = 0 := by
    simp [hyperVertical]
    ring
  rw [hyperMoment_fderiv]
  simp only [he]
  simp only [hyperVertical,dot_angle,sub_self,Complex.zero_re,Complex.zero_im,
    ← Pi.zero_def,map_zero]
  rfl

theorem rotation_vertical (p : (ι → ℂ) × (ι → ℂ)) (r : hyperLie U) :
    fderiv ℝ fibreRotationMoment p (hyperVertical p r) = 0 := by
  rw [fibreRotationMoment_fderiv]
  exact Finset.sum_eq_zero fun _ _ => dot_angle _ _

def rotationDifferential (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (p : (ι → ℂ) × (ι → ℂ)) :=
  orbitDifferential (fderiv ℝ (hyperMoment U) p).ker (hyperVertical (U := U) p)
    (fderiv ℝ fibreRotationMoment p).toLinearMap (rotation_vertical p)

/-- The regular-value condition on the uncut hypertoric quotient. -/
def RotationQuotientRegular (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) (d : ℝ) : Prop :=
  ∀ p, hyperMoment U p = (U.range.mkQ (fun i => (lam i : ℝ)), 0, 0) →
    fibreRotationMoment p = d → Function.Surjective (rotationDifferential U p)

theorem rotationQuotientRegular_iff :
    RotationQuotientRegular U lam d ↔ RotationRegular U lam d := by
  unfold RotationQuotientRegular rotationDifferential RotationRegular
  simp only [orbitDifferential_onto_iff]
  rfl

theorem originalBalance_vertical (p : ((ι → ℂ) × (ι → ℂ)) × ℂ) (a : hyperLie U × ℝ) :
    fderiv ℝ originalBalance p (originalVertical p a) = 0 := by
  funext i
  rw [originalBalance_fderiv]
  exact sub_eq_zero.mpr ((dot_angle _ _).trans (dot_angle _ _).symm)

/-- The cutting action rotates the complex moment. Its derivative
along each infinitesimal orbit is zero on the complex zero level. -/
theorem originalVertical_tangent {p : ((ι → ℂ) × (ι → ℂ)) × ℂ}
    (hp : combinedCutMoment U p = ((U.range.mkQ (fun i => (lam i : ℝ)),0,0),d))
    (a : hyperLie U × ℝ) :
    fderiv ℝ (combinedCutMoment U) p (originalVertical p a) = 0 := by
  have h := congrArg Prod.fst hp
  change hyperMoment U p.1 = (_,_,_) at h
  rw [hyperMoment, Prod.mk.injEq, Prod.mk.injEq] at h
  have hc (i : ι) : p.1.2 i * (originalVertical p a).1.1 i +
      p.1.1 i * (originalVertical p a).1.2 i =
      Complex.I * (a.2 : ℂ) * (p.1.1 i * p.1.2 i) := by
    simp [originalVertical]
    ring
  have hr : (fun i => (Complex.I * (a.2 : ℂ) * (p.1.1 i * p.1.2 i)).re) =
      (-a.2) • (fun i => (p.1.1 i * p.1.2 i).im) := by
    funext i
    simp
  have hi : (fun i => (Complex.I * (a.2 : ℂ) * (p.1.1 i * p.1.2 i)).im) =
      a.2 • (fun i => (p.1.1 i * p.1.2 i).re) := by
    funext i
    simp
  rw [combinedCutMoment_fderiv,hyperMoment_fderiv,fibreRotationMoment_fderiv,coordMoment_dot]
  simp only [hc,hr,hi,map_smul,h.2.1,h.2.2,smul_zero]
  simp only [originalVertical,dot_angle,
    sub_self,← Pi.zero_def,map_zero,Finset.sum_const_zero,add_zero]
  rfl

/-- On a constrained velocity the real moment derivative belongs
to the range of the inclusion U of residual covectors. -/
theorem originalBalance_range {p v : ((ι → ℂ) × (ι → ℂ)) × ℂ}
    (hv : fderiv ℝ (combinedCutMoment U) p v = 0) :
    fderiv ℝ originalBalance p v ∈ U.range := by
  rw [combinedCutMoment_fderiv,hyperMoment_fderiv] at hv
  have he := congrArg (fun z => z.1.1) hv
  simp only [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Prod.fst_zero] at he
  have hb : fderiv ℝ originalBalance p v =
      (fun i => dot (p.1.1 i) (v.1.1 i) - dot (p.1.2 i) (v.1.2 i)) :=
    funext (originalBalance_fderiv p v)
  rw [hb]
  exact he

/-- Undo the inclusion of the residual covectors. The linear extension
off its range is immaterial on the constrained tangent space. -/
def balanceInverse (hU : Function.Injective U) : (ι → ℝ) →ₗ[ℝ] (σ → ℝ) :=
  (U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hU)).choose

omit [Fintype ι] in
theorem balanceInverse_apply (hU : Function.Injective U) (u : σ → ℝ) :
    balanceInverse hU (U u) = u :=
  DFunLike.congr_fun
    (U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hU)).choose_spec u

def residualDifferential (hU : Function.Injective U) (p : ((ι → ℂ) × (ι → ℂ)) × ℂ) :=
  orbitDifferential (fderiv ℝ (combinedCutMoment U) p).ker (originalVertical (U := U) p)
    ((balanceInverse hU).comp (fderiv ℝ originalBalance p).toLinearMap)
    (fun a => (congrArg (balanceInverse hU) (originalBalance_vertical p a)).trans (map_zero _))

theorem residualDifferential_onto_iff (hU : Function.Injective U)
    (p : ((ι → ℂ) × (ι → ℂ)) × ℂ) :
    Function.Surjective (residualDifferential hU p) ↔
      ∀ u : σ → ℝ, ∃ v, fderiv ℝ (combinedCutMoment U) p v = 0 ∧
        fderiv ℝ originalBalance p v = U u := by
  rw [residualDifferential,orbitDifferential_onto_iff]
  refine forall_congr' fun u => exists_congr fun v => and_congr_right fun hv => ?_
  obtain ⟨w,hw⟩ := originalBalance_range (p := p) (U := U) (v := v) hv
  change balanceInverse hU (fderiv ℝ originalBalance p v) = u ↔ _
  rw [← hw,balanceInverse_apply,hU.eq_iff]

/-- In the image, the derivative on each tangent quotient is onto. -/
def ResidualQuotientRegular (hU : Function.Injective U) (lam : ι → ℤ) (d : ℝ)
    (x : σ → ℝ) : Prop :=
  (∃ p, combinedCutMoment U p = ((U.range.mkQ (fun i => (lam i : ℝ)),0,0),d) ∧
    originalBalance p = (fun i => U x i + (lam i : ℝ))) ∧
  ∀ p, combinedCutMoment U p = ((U.range.mkQ (fun i => (lam i : ℝ)),0,0),d) →
    originalBalance p = (fun i => U x i + (lam i : ℝ)) →
      Function.Surjective (residualDifferential hU p)

theorem residualQuotientRegular_iff (hU : Function.Injective U) (x : σ → ℝ) :
    ResidualQuotientRegular hU lam d x ↔ OriginalResidualRegular U lam d x := by
  simp only [ResidualQuotientRegular,OriginalResidualRegular,residualDifferential_onto_iff]

end Cutting.Degeneration.Transport

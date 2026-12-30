module

public import Cutting.Degeneration.RegularCriterion
public import Cutting.Degeneration.PairVelocity
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Regularity of the hyperkähler parameter

In the dual exact sequence, restriction to the Lie algebra of K has
kernel the image of U. Use the corresponding quotient as the target
of each real component of the hyperkähler moment map of Part II, §2.1.
The differential at a pair of zero entries has a zero row before
restriction. Modulo the range of U, this is harmless precisely when
we can prescribe the values of U on the simultaneous zeros.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι]
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ}

/-- Real moment, then real and imaginary parts of the complex moment. -/
def hyperMoment (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (p : (ι → ℂ) × (ι → ℂ)) :
    ((ι → ℝ) ⧸ U.range) × ((ι → ℝ) ⧸ U.range) × ((ι → ℝ) ⧸ U.range) :=
  (U.range.mkQ (fun i => coordMoment (p.1 i) - coordMoment (p.2 i)),
   U.range.mkQ (fun i => (p.1 i * p.2 i).re),
   U.range.mkQ (fun i => (p.1 i * p.2 i).im))

/-- Regularity of (ν,0), with ν the class of the given integral lift. -/
def HyperRegular (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) : Prop :=
  ∀ p, hyperMoment U p = (U.range.mkQ (fun i => (lam i : ℝ)), 0, 0) →
    Function.Surjective (fderiv ℝ (hyperMoment U) p)

set_option maxHeartbeats 1000000 in
private theorem hyperMoment_calc (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (p : (ι → ℂ) × (ι → ℂ)) :
    DifferentiableAt ℝ (hyperMoment U) p ∧ ∀ v, fderiv ℝ (hyperMoment U) p v =
      (U.range.mkQ (fun i => dot (p.1 i) (v.1 i) - dot (p.2 i) (v.2 i)),
       U.range.mkQ (fun i => (p.2 i * v.1 i + p.1 i * v.2 i).re),
       U.range.mkQ (fun i => (p.2 i * v.1 i + p.1 i * v.2 i).im)) := by
  let _ : IsClosed (U.range : Set (ι → ℝ)) := U.range.isClosed_of_finiteDimensional
  let z : ι → ((ι → ℂ) × (ι → ℂ)) →L[ℝ] ℂ :=
    fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let w : ι → ((ι → ℂ) × (ι → ℂ)) →L[ℝ] ℂ :=
    fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have hd := coordMoment_contDiff.differentiable (by simp)
  have hr := hasFDerivAt_pi.mpr fun i =>
    (((hd (z i p)).hasFDerivAt.comp p (z i).hasFDerivAt).sub
      ((hd (w i p)).hasFDerivAt.comp p (w i).hasFDerivAt))
  have hp (i : ι) := ((w i).hasFDerivAt (x := p)).mul (z i).hasFDerivAt
  have hx := hasFDerivAt_pi.mpr fun i => Complex.reCLM.hasFDerivAt.comp p (hp i)
  have hy := hasFDerivAt_pi.mpr fun i => Complex.imCLM.hasFDerivAt.comp p (hp i)
  have he := (U.range.mkQL.hasFDerivAt.comp p hr).prodMk
    ((U.range.mkQL.hasFDerivAt.comp p hx).prodMk (U.range.mkQL.hasFDerivAt.comp p hy))
  have hm : hyperMoment U = fun q =>
      (U.range.mkQ (fun i => coordMoment (q.1 i) - coordMoment (q.2 i)),
       U.range.mkQ (fun i => (q.2 i * q.1 i).re),
       U.range.mkQ (fun i => (q.2 i * q.1 i).im)) := by
    funext q
    simp [hyperMoment, mul_comm]
  rw [hm]
  refine ⟨he.differentiableAt,fun v => ?_⟩
  simp only [← coordMoment_dot]
  exact DFunLike.congr_fun he.fderiv v

theorem hyperMoment_differentiable (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    Differentiable ℝ (hyperMoment U) := fun p => (hyperMoment_calc U p).1

theorem hyperMoment_fderiv (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (p v : (ι → ℂ) × (ι → ℂ)) :
    fderiv ℝ (hyperMoment U) p v =
      (U.range.mkQ (fun i => dot (p.1 i) (v.1 i) - dot (p.2 i) (v.2 i)),
       U.range.mkQ (fun i => (p.2 i * v.1 i + p.1 i * v.2 i).re),
       U.range.mkQ (fun i => (p.2 i * v.1 i + p.1 i * v.2 i).im)) :=
  (hyperMoment_calc U p).2 v

/-- The exact rank test before taking the compact quotient. Nonzero
pairs can lift an arbitrary triple by the single-pair calculation.
At a zero pair the three velocities must all be absorbed by U. -/
theorem hyperMoment_rank_iff (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (p : (ι → ℂ) × (ι → ℂ)) :
    Function.Surjective (fderiv ℝ (hyperMoment U) p) ↔
      ∀ y : ι → ℝ, ∃ b, ∀ i, p.1 i = 0 → p.2 i = 0 → U b i = y i := by
  constructor
  · intro hr y
    obtain ⟨v,hv⟩ := hr (U.range.mkQ y, 0, 0)
    rw [hyperMoment_fderiv] at hv
    obtain ⟨b,hb⟩ := (Submodule.Quotient.eq U.range).mp (congrArg Prod.fst hv.symm)
    refine ⟨b,fun i hi hi' => ?_⟩
    simp [hb,hi,hi',dot]
  · rintro hr ⟨m,u,v⟩
    obtain ⟨r,rfl⟩ := U.range.mkQ_surjective m
    obtain ⟨s,rfl⟩ := U.range.mkQ_surjective u
    obtain ⟨t,rfl⟩ := U.range.mkQ_surjective v
    obtain ⟨a,ha⟩ := hr r
    obtain ⟨b,hb⟩ := hr s
    obtain ⟨c,hc⟩ := hr t
    let P := fun i => ((s i - U b i : ℝ) : ℂ) + ((t i - U c i : ℝ) : ℂ) * Complex.I
    have h (i : ι) : ∃ z w : ℂ, p.2 i * z + p.1 i * w = P i ∧
        dot (p.1 i) z - dot (p.2 i) w = r i - U a i := by
      by_cases hi : p.1 i ≠ 0 ∨ p.2 i ≠ 0
      · exact pair_lift hi _ _
      push Not at hi
      refine ⟨0,0,?_⟩
      simp [P,ha i hi.1 hi.2,hb i hi.1 hi.2,hc i hi.1 hi.2,dot]
    choose z w hp hd using h
    refine ⟨(z,w),?_⟩
    rw [hyperMoment_fderiv]
    symm
    refine Prod.ext ((Submodule.Quotient.eq U.range).mpr ⟨a,?_⟩)
      (Prod.ext ((Submodule.Quotient.eq U.range).mpr ⟨b,?_⟩)
        ((Submodule.Quotient.eq U.range).mpr ⟨c,?_⟩))
    · funext i
      simp [hd]
    · funext i
      simp [hp,P]
    · funext i
      simp [hp,P]

omit [Fintype ι] in
/-- The point of the extended core over x belongs to the original
moment level, even for x outside the polyhedron of the chosen cut. -/
theorem hyperMoment_core (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) (x : σ → ℝ) :
    hyperMoment U ((fun i => coreEntry (U x i + (lam i : ℝ))),
      (fun i => coreEntry (-(U x i + (lam i : ℝ))))) =
      (U.range.mkQ (fun i => (lam i : ℝ)), 0, 0) := by
  have hp (r : ℝ) : coreEntry r * coreEntry (-r) = 0 := by
    rcases le_total r 0 with h | h
    · rw [coreEntry_zero h,zero_mul]
    · rw [coreEntry_zero (neg_nonpos.mpr h),mul_zero]
  have hm (r : ℝ) : coordMoment (coreEntry r) - coordMoment (coreEntry (-r)) = r := by
    rw [coreEntry_moment,coreEntry_moment]
    rcases le_total r 0 with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
  refine Prod.ext ((Submodule.Quotient.eq U.range).mpr ⟨x,?_⟩) ?_
  · funext i
    simp only [Pi.sub_apply,hm,add_sub_cancel_right]
  · simp only [hyperMoment,hp,Complex.zero_re,Complex.zero_im,← Pi.zero_def,map_zero]

/-- The regular value condition in Part II forces linear independence
of all normals through each real x. Taking only the real component
of the differential at one point in each fibre suffices. -/
theorem hyperRegular_simple (h : HyperRegular U lam) :
    ∀ x : σ → ℝ, LinearIndependent ℝ
      (fun i : {i // U x i + (lam i : ℝ) = 0} => (LinearMap.proj i.val).comp U) := by
  classical
  intro x
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g hg i
  obtain ⟨b,hb⟩ := (hyperMoment_rank_iff U _).mp (h _ (hyperMoment_core U lam x))
    (fun j => if j = i.val then 1 else 0)
  have h' (j : {j // U x j + (lam j : ℝ) = 0}) :
      U b j.val = if j = i then 1 else 0 := by
    have he := hb j.val (coreEntry_zero j.property.le)
      (coreEntry_zero (neg_nonpos.mpr j.property.ge))
    simpa only [Subtype.val_inj] using he
  have hv := DFunLike.congr_fun hg b
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.zero_apply, h',smul_eq_mul] at hv
  simpa using hv

/-- Conversely, the active normals govern every point of the
hyperkähler level. Their independence allows us to prescribe all
entries on the wall, including the simultaneous zeros of a given pair. -/
theorem hyperRegular_iff_simple [Fintype σ] :
    HyperRegular U lam ↔ ∀ x : σ → ℝ, LinearIndependent ℝ
      (fun i : {i // U x i + (lam i : ℝ) = 0} => (LinearMap.proj i.val).comp U) := by
  refine ⟨hyperRegular_simple,fun hs p hp => ?_⟩
  obtain ⟨x,hx⟩ := (Submodule.Quotient.eq U.range).mp (congrArg Prod.fst hp)
  apply (hyperMoment_rank_iff U p).mpr
  intro y
  let I := {i // U x i + (lam i : ℝ) = 0}
  let B := Finsupp.linearCombination ℝ (fun i : I => (LinearMap.proj i.val).comp U)
  have hB : Function.Surjective B.flip := LinearMap.flip_surjective_iff₂.mpr (hs x)
  obtain ⟨b,hb⟩ := hB (Finsupp.linearCombination ℝ (fun i : I => y i.val))
  refine ⟨b,fun i hi hi' => ?_⟩
  have h0 : U x i + (lam i : ℝ) = 0 := by
    simp [hx,hi,hi',coordMoment_zero]
  have hv := DFunLike.congr_fun hb (Finsupp.single (⟨i,h0⟩ : I) (1 : ℝ))
  simpa [B,LinearMap.flip_apply] using hv

end Cutting.Degeneration.Transport

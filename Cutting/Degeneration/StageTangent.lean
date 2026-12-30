module

public import Cutting.Degeneration.StageApplications
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Tangent spaces in reduction by stages

At a representative on the combined level, first divide its hyperkähler
velocities by the infinitesimal kernel action, keeping the cutting line.
The remaining equation is the sum of the descended rotation differential
and the moment differential on the line. The projection between level
kernels is surjective. Its kernel consists precisely of velocities from
the first group. Dividing by the remaining circle therefore reproduces
the tangent quotient used for the simultaneous cut.

These are tangent spaces in orbifold charts, before dividing by any
finite stabiliser.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

abbrev hyperLevelTangent (x : (ι → ℂ) × (ι → ℂ)) :=
  (fderiv ℝ (hyperMoment (normalMap W)) x).ker

abbrev hyperOrbitTangent (x : (ι → ℂ) × (ι → ℂ)) :=
  (hyperLevelTangent W x) ⧸
    verticalSpace (hyperLevelTangent W x) (hyperVertical (U := normalMap W) x)

abbrev originalLevelTangent (p : StageAmbient ι) :=
  (fderiv ℝ (combinedCutMoment (normalMap W)) p).ker

abbrev originalOrbitTangent (p : StageAmbient ι) :=
  (originalLevelTangent W p) ⧸
    verticalSpace (originalLevelTangent W p) (originalVertical (U := normalMap W) p)

/-- The differential of the cutting moment on the product of the
uncut quotient with the auxiliary complex line. -/
def rotatedDifferential (p : StageAmbient ι) :
    hyperOrbitTangent W p.1 × ℂ →ₗ[ℝ] ℝ :=
  (rotationDifferential (normalMap W) p.1).coprod (fderiv ℝ coordMoment p.2).toLinearMap

theorem rotatedDifferential_mk (p : StageAmbient ι)
    (v : hyperLevelTangent W p.1) (y : ℂ) :
    rotatedDifferential W p (Submodule.Quotient.mk v,y) =
      fderiv ℝ fibreRotationMoment p.1 v.val + fderiv ℝ coordMoment p.2 y := rfl

theorem rotatedDifferential_surjective {p : StageAmbient ι}
    (h : CombinedCutRegular (normalMap W) lam d) (hp : p ∈ originalLevel W lam d) :
    Function.Surjective (rotatedDifferential W p) := by
  intro t
  obtain ⟨v,hv⟩ := h p hp (0,t)
  rw [combinedCutMoment_fderiv] at hv
  exact ⟨(Submodule.Quotient.mk (⟨v.1,congrArg Prod.fst hv⟩ : hyperLevelTangent W p.1),v.2),
    congrArg Prod.snd hv⟩

theorem originalLevelTangent_iff (p v : StageAmbient ι) :
    v ∈ originalLevelTangent W p ↔ v.1 ∈ hyperLevelTangent W p.1 ∧
      fderiv ℝ fibreRotationMoment p.1 v.1 + fderiv ℝ coordMoment p.2 v.2 = 0 := by
  change fderiv ℝ (combinedCutMoment (normalMap W)) p v = 0 ↔ _
  rw [combinedCutMoment_fderiv]
  exact (Prod.mk.injEq ..).to_iff

/-- Project a simultaneous level velocity to the level after the first quotient. -/
def stageTangentProjection (p : StageAmbient ι) :
    originalLevelTangent W p →ₗ[ℝ] (rotatedDifferential W p).ker where
  toFun v := ⟨(Submodule.Quotient.mk
    (⟨v.val.1,((originalLevelTangent_iff W p v.val).mp v.property).1⟩ :
      hyperLevelTangent W p.1),v.val.2),
    ((originalLevelTangent_iff W p v.val).mp v.property).2⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem stageTangentProjection_surjective (p : StageAmbient ι) :
    Function.Surjective (stageTangentProjection W p) := by
  rintro ⟨⟨x,y⟩,hx⟩
  obtain ⟨v,rfl⟩ := (verticalSpace (hyperLevelTangent W p.1)
    (hyperVertical (U := normalMap W) p.1)).mkQ_surjective x
  exact ⟨⟨(v.val,y),(originalLevelTangent_iff W p _).mpr ⟨v.property,hx⟩⟩,rfl⟩

private theorem mem_verticalSpace_iff {E I : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup I] [Module ℝ I] (S : Submodule ℝ E) (V : I → E)
    (L : I →ₗ[ℝ] E) (h : ∀ a, L a = V a) (v : S) :
    v ∈ verticalSpace S V ↔ ∃ a, L a = v.val := by
  change v.val ∈ Submodule.span ℝ (Set.range V) ↔ _
  rw [← show (L.range : Set E) = Set.range V from congrArg Set.range (funext h),
    Submodule.span_eq]
  rfl

variable {p : StageAmbient ι} (hp : p ∈ originalLevel W lam d)

/-- Simultaneous orbit velocity with values in the kernel of the constraints. -/
def originalLevelVelocity : stageLie W →ₗ[ℝ] originalLevelTangent W p :=
  ((stageAction W).velocity p).toLinearMap.codRestrict _ (by
    intro a
    change fderiv ℝ (combinedCutMoment (normalMap W)) p ((stageAction W).velocity p a) = 0
    rw [stageAction_velocity]
    exact originalVertical_tangent hp a)

theorem originalLevelVelocity_apply (a : stageLie W) :
    (originalLevelVelocity W hp a).val = originalVertical p a :=
  stageAction_velocity W p a

/-- The remaining circle rotates both the cotangent entries and the cutting line. -/
def stagedCircleVelocity : ℝ →ₗ[ℝ] (rotatedDifferential W p).ker :=
  (stageTangentProjection W p).comp
    ((originalLevelVelocity W hp).comp (LinearMap.inr ℝ _ ℝ))

/-- The two components are represented by the usual angular velocities
on the cotangent factor and the auxiliary line. -/
theorem stagedCircleVelocity_apply (c : ℝ) :
    ∃ v : hyperLevelTangent W p.1,
      v.val = (0, fun i => Complex.I * (c : ℂ) * p.1.2 i) ∧
      (stagedCircleVelocity W hp c).val =
        (Submodule.Quotient.mk v,Complex.I * (c : ℂ) * p.2) := by
  let z := originalLevelVelocity W hp (0,c)
  refine ⟨⟨z.val.1,((originalLevelTangent_iff W p z.val).mp z.property).1⟩,?_,Prod.ext rfl ?_⟩
  · change z.val.1 = _
    simp [z,originalLevelVelocity_apply,originalVertical,← Pi.zero_def]
  · have he := congrArg Prod.snd (originalLevelVelocity_apply W hp (0,c))
    exact he

theorem stageTangentProjection_eq_zero (v : originalLevelTangent W p) :
    stageTangentProjection W p v = 0 ↔ ∃ r, originalLevelVelocity W hp (r,0) = v := by
  let u : hyperLevelTangent W p.1 :=
    ⟨v.val.1,((originalLevelTangent_iff W p v.val).mp v.property).1⟩
  have he : stageTangentProjection W p v = 0 ↔
      (Submodule.Quotient.mk u : hyperOrbitTangent W p.1) = 0 ∧ v.val.2 = 0 :=
    ⟨fun h => ⟨congrArg (fun x => x.val.1) h,congrArg (fun x => x.val.2) h⟩,
      fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  rw [he,Submodule.Quotient.mk_eq_zero,mem_verticalSpace_iff _ _
    ((hyperAction W).velocity p.1).toLinearMap (hyperAction_velocity W p.1)]
  have hr (r : hyperLie (normalMap W)) :
      (originalLevelVelocity W hp (r,0)).val = ((hyperAction W).velocity p.1 r,0) := by
    rw [originalLevelVelocity_apply,hyperAction_velocity]
    simp [originalVertical,hyperVertical]
  constructor
  · rintro ⟨⟨r,hr'⟩,hy⟩
    exact ⟨r,Subtype.ext ((hr r).trans (Prod.ext hr' hy.symm))⟩
  · rintro ⟨r,rfl⟩
    exact ⟨⟨r,(congrArg Prod.fst (hr r)).symm⟩,congrArg Prod.snd (hr r)⟩

theorem stageTangentProjection_velocity (a : stageLie W) :
    stageTangentProjection W p (originalLevelVelocity W hp a) = stagedCircleVelocity W hp a.2 := by
  have h := (stageTangentProjection_eq_zero W hp _).mpr ⟨a.1,rfl⟩
  have he : a = (a.1,0) + (0,a.2) := by simp
  calc
    _ = stageTangentProjection W p (originalLevelVelocity W hp ((a.1,0) + (0,a.2))) :=
      congrArg (fun b => stageTangentProjection W p (originalLevelVelocity W hp b)) he
    _ = _ := by rw [map_add,map_add,h,zero_add]; rfl

/-- No infinitesimal stabiliser remains for the cutting circle after quotienting by K. -/
theorem stagedCircleVelocity_injective (h : CombinedCutRegular (normalMap W) lam d) :
    Function.Injective (stagedCircleVelocity W hp) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨r,hr⟩ := (stageTangentProjection_eq_zero W hp
    (originalLevelVelocity W hp (0,c))).mp hc
  have he : (r,(0 : ℝ)) = (0,c) := stageExp_injective W h hp (congrArg Subtype.val hr)
  exact (congrArg Prod.snd he).symm

abbrev stagedOrbitTangent :=
  (rotatedDifferential W p).ker ⧸ (stagedCircleVelocity W hp).range

def stageTangentMap : originalLevelTangent W p →ₗ[ℝ] stagedOrbitTangent W hp :=
  (stagedCircleVelocity W hp).range.mkQ.comp (stageTangentProjection W p)

theorem stageTangentMap_surjective : Function.Surjective (stageTangentMap W hp) :=
  (stagedCircleVelocity W hp).range.mkQ_surjective.comp (stageTangentProjection_surjective W p)

/-- A projected velocity is a circle velocity precisely when the original
velocity is a combined orbit velocity. -/
theorem stageTangentMap_kernel :
    (stageTangentMap W hp).ker =
      verticalSpace (originalLevelTangent W p) (originalVertical (U := normalMap W) p) := by
  ext v
  change (Submodule.Quotient.mk (stageTangentProjection W p v) : stagedOrbitTangent W hp) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero,mem_verticalSpace_iff _ _
    ((stageAction W).velocity p).toLinearMap (stageAction_velocity W p)]
  constructor
  · rintro ⟨c,hc⟩
    have hz : stageTangentProjection W p (v - originalLevelVelocity W hp (0,c)) = 0 := by
      rw [map_sub,stageTangentProjection_velocity,sub_eq_zero]
      exact hc.symm
    obtain ⟨r,hr⟩ := (stageTangentProjection_eq_zero W hp _).mp hz
    have he : originalLevelVelocity W hp ((r,0) + (0,c)) = v := by
      rw [map_add,hr,sub_add_cancel]
    exact ⟨(r,0) + (0,c),congrArg Subtype.val he⟩
  · rintro ⟨a,ha⟩
    have he : originalLevelVelocity W hp a = v := Subtype.ext ha
    exact ⟨a.2,(stageTangentProjection_velocity W hp a).symm.trans
      (congrArg (stageTangentProjection W p) he)⟩

/-- Reduction in stages at the level of tangent quotients. No regularity
hypothesis is needed for the linear identification itself. -/
def stageTangentEquiv : originalOrbitTangent W p ≃ₗ[ℝ] stagedOrbitTangent W hp :=
  (Submodule.quotEquivOfEq _ _ (stageTangentMap_kernel W hp).symm).trans
    ((stageTangentMap W hp).quotKerEquivOfSurjective (stageTangentMap_surjective W hp))

theorem stageTangentEquiv_mk (v : originalLevelTangent W p) :
    stageTangentEquiv W hp (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (stageTangentProjection W p v) := by
  rw [stageTangentEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- Transport the residual differential to the staged quotient. -/
def stagedResidualDifferential (hi : Function.Injective (normalMap W)) :
    stagedOrbitTangent W hp →ₗ[ℝ] (σ → ℝ) :=
  (residualDifferential hi p).comp (stageTangentEquiv W hp).symm.toLinearMap

theorem stagedResidualDifferential_mk (hi : Function.Injective (normalMap W))
    (v : originalLevelTangent W p) :
    stagedResidualDifferential W hp hi (Submodule.Quotient.mk (stageTangentProjection W p v)) =
      balanceInverse hi (fderiv ℝ originalBalance p v.val) := by
  rw [← stageTangentEquiv_mk W hp,stagedResidualDifferential,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
  rfl

theorem stagedResidualDifferential_onto_iff (hi : Function.Injective (normalMap W)) :
    Function.Surjective (stagedResidualDifferential W hp hi) ↔
      Function.Surjective (residualDifferential hi p) := by
  constructor
  · intro h u
    obtain ⟨v,hv⟩ := h u
    exact ⟨(stageTangentEquiv W hp).symm v,hv⟩
  · intro h
    exact h.comp (stageTangentEquiv W hp).symm.surjective

end Cutting.Degeneration.Transport

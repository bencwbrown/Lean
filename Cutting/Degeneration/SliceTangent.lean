module

public import Cutting.Degeneration.FiniteSlice
public import Cutting.Degeneration.OrbitDifferential
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The tangent space of a uniformising chart

A small motion along the group orbit, followed by normalisation,
takes values in a finite set and hence is locally constant. Thus
normalisation kills every orbit velocity. Since it fixes the slice,
the derivative of the parametrisation is injective even after
passing to the tangent quotient.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport.FiniteSlice

variable {E A G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CommGroup G] [TopologicalSpace G] {R : SliceAction E A G}
  {Z : Set E} {p : Z} {m : ℕ} (C : FiniteSlice R Z p m)
  (hinv : ∀ g, MapsTo (R.act g) Z Z)

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

include hinv in
theorem normalise_orbit {x : E} (hx : x ∈ C.P) :
    ∀ᶠ a in 𝓝 (0 : A), C.normalise (R.act (R.exp a) x) = x := by
  let _ := C.finite
  let S := range (fun g : R.stabiliser p.val => R.act g.val x)
  have hS : S.Finite := finite_range _
  have hU : IsOpen (S \ {x})ᶜ := hS.sdiff.isClosed.isOpen_compl
  let f (a : A) := R.act (R.exp a) x
  have hf : Continuous f := R.continuous.comp (R.exp_cont.prodMk continuous_const)
  have h₀ : f 0 = x := by rw [show f 0 = R.act (R.exp 0) x from rfl,R.exp_zero,R.one]
  have ht : Tendsto f (𝓝 0) (𝓝 x) := h₀ ▸ hf.continuousAt (x := 0)
  have hu : C.normalise x ∈ (S \ {x})ᶜ := by simp [C.fixes hx]
  have hc := ((C.normalise_smooth hx).continuousAt.tendsto.comp ht).eventually
    (hU.eventually_mem hu)
  filter_upwards [ht.eventually (C.correct x hx),hc] with a ha ha'
  let g := R.exp (C.angle (f a)) * R.exp a
  have he : R.act g x = C.normalise (f a) := R.mul _ _ _
  have hg : g ∈ R.stabiliser p.val := C.returns _ hx g (by
    rw [he]
    exact ha (hinv _ (C.level hx)))
  by_contra hn
  exact ha' ⟨⟨⟨g,hg⟩,he⟩,hn⟩

include hinv in
theorem normalise_velocity {x : E} (hx : x ∈ C.P) (a : A) :
    fderiv ℝ C.normalise x (R.velocity x a) = 0 := by
  let f (u : A) := R.act (R.exp u) x
  have h₀ : f 0 = x := by simp [f,R.exp_zero,R.one]
  have hf : ContDiff ℝ ∞ f := R.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hd : DifferentiableAt ℝ C.normalise (f 0) := by
    rw [h₀]
    exact (C.normalise_smooth hx).differentiableAt (by simp)
  have he : C.normalise ∘ f =ᶠ[𝓝 0] fun _ => x := C.normalise_orbit hinv hx
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp 0 hd (hf.differentiable (by simp) _),h₀,fderiv_const_apply] at h
  exact DFunLike.congr_fun h a

theorem normalise_lift (z : C.coords.D) (w : Fin m → ℝ) :
    fderiv ℝ C.normalise (C.coords.lift z.val) (fderiv ℝ C.coords.lift z.val w) =
      fderiv ℝ C.coords.lift z.val w := by
  have he : C.normalise ∘ C.coords.lift =ᶠ[𝓝 z.val] C.coords.lift :=
    (C.coords.openD.eventually_mem z.property).mono fun _ h => C.fixes (C.coords.back h)
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((C.normalise_smooth (C.coords.back z.property)).differentiableAt (by simp))
    ((C.coords.lift_smooth _ z.property).differentiableAt (by simp))] at h
  exact DFunLike.congr_fun h w

theorem read_lift (z : C.coords.D) (w : Fin m → ℝ) :
    fderiv ℝ C.coords.read (C.coords.lift z.val) (fderiv ℝ C.coords.lift z.val w) = w := by
  have he : C.coords.read ∘ C.coords.lift =ᶠ[𝓝 z.val] id :=
    (C.coords.openD.eventually_mem z.property).mono fun _ h => C.coords.right h
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((C.coords.smooth _ (C.coords.back z.property)).differentiableAt (by simp))
    ((C.coords.lift_smooth _ z.property).differentiableAt (by simp)),fderiv_id] at h
  exact DFunLike.congr_fun h w

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (F : E → H) (hs : ContDiff ℝ ∞ F) (hz : ∀ x, x ∈ Z ↔ F x = F p.val)
  (z : C.coords.D)

include hs hz in
theorem lift_mem_ker (w : Fin m → ℝ) :
    fderiv ℝ C.coords.lift z.val w ∈ (fderiv ℝ F (C.coords.lift z.val)).ker := by
  have he : F ∘ C.coords.lift =ᶠ[𝓝 z.val] fun _ => F p.val :=
    (C.coords.openD.eventually_mem z.property).mono fun _ h =>
      (hz _).mp (C.level (C.coords.back h))
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hs.differentiable (by simp) _)
    ((C.coords.lift_smooth _ z.property).differentiableAt (by simp)),fderiv_const_apply] at h
  exact DFunLike.congr_fun h w

def tangentLift : (Fin m → ℝ) →ₗ[ℝ] (fderiv ℝ F (C.coords.lift z.val)).ker :=
  (fderiv ℝ C.coords.lift z.val).toLinearMap.codRestrict _ (C.lift_mem_ker F hs hz z)

theorem tangentLift_apply (w : Fin m → ℝ) :
    (C.tangentLift F hs hz z w).val = fderiv ℝ C.coords.lift z.val w := rfl

variable {V : Type} [AddCommGroup V] [Module ℝ V]
  (T : (fderiv ℝ F (C.coords.lift z.val)).ker →ₗ[ℝ] V)
  (hT : ∀ v, T v = 0 → ∃ a, R.velocity (C.coords.lift z.val) a = v.val)

include hinv hT in
theorem tangent_injective : Function.Injective (T.comp (C.tangentLift F hs hz z)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  obtain ⟨a,ha⟩ := hT _ hw
  rw [C.tangentLift_apply] at ha
  rw [← C.read_lift z w,← C.normalise_lift z w,← ha,
    C.normalise_velocity hinv (C.coords.back z.property),map_zero]

variable [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V = m)

/-- Identification with any presentation of the tangent quotient. -/
def tangentEquiv : (Fin m → ℝ) ≃ₗ[ℝ] V :=
  (T.comp (C.tangentLift F hs hz z)).linearEquivOfInjective
    (C.tangent_injective hinv F hs hz z T hT) ((Module.finrank_fin_fun ℝ).trans hd.symm)

theorem tangentEquiv_apply (w : Fin m → ℝ) :
    C.tangentEquiv hinv F hs hz z T hT hd w = T (C.tangentLift F hs hz z w) := rfl

include hs hz hinv in
theorem velocity_mem_ker (a : A) :
    R.velocity (C.coords.lift z.val) a ∈ (fderiv ℝ F (C.coords.lift z.val)).ker := by
  let x := C.coords.lift z.val
  let f (u : A) := R.act (R.exp u) x
  have hf : ContDiff ℝ ∞ f := R.smooth.comp (contDiff_id.prodMk contDiff_const)
  have h₀ : f 0 = x := by simp [f,R.exp_zero,R.one]
  have he : F ∘ f =ᶠ[𝓝 0] fun _ => F p.val :=
    Eventually.of_forall fun u => (hz _).mp
      (hinv (R.exp u) (C.level (C.coords.back z.property)))
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hs.differentiable (by simp) _) (hf.differentiable (by simp) _),
    h₀,fderiv_const_apply] at h
  exact DFunLike.congr_fun h a

variable (D : A → E) (hD : ∀ a, R.velocity (C.coords.lift z.val) a = D a)

include hD in
theorem vertical_iff (v : (fderiv ℝ F (C.coords.lift z.val)).ker) :
    v ∈ verticalSpace (fderiv ℝ F (C.coords.lift z.val)).ker D ↔
      ∃ a, R.velocity (C.coords.lift z.val) a = v.val := by
  let L := (R.velocity (C.coords.lift z.val)).toLinearMap
  have he : (L.range : Set E) = range D := congrArg range (funext hD)
  change v.val ∈ Submodule.span ℝ (range D) ↔ _
  rw [← he,Submodule.span_eq]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ H]
  (ho : Function.Surjective (fderiv ℝ F (C.coords.lift z.val)))
  (hi : Function.Injective (R.velocity (C.coords.lift z.val)))
  (hdim : ∀ B : E →L[ℝ] A, Function.Surjective
    (fderiv ℝ (fun x => (F x,B x)) (C.coords.lift z.val)) →
    Module.finrank ℝ (fderiv ℝ (fun x => (F x,B x)) (C.coords.lift z.val)).ker = m)

include hinv hs hz hD ho hi hdim in
theorem quotient_finrank :
    Module.finrank ℝ ((fderiv ℝ F (C.coords.lift z.val)).ker ⧸
      verticalSpace (fderiv ℝ F (C.coords.lift z.val)).ker D) = m := by
  let x := C.coords.lift z.val
  let K := (fderiv ℝ F x).ker
  let L := (R.velocity x).toLinearMap
  have hk := C.velocity_mem_ker hinv F hs hz z
  let U : A →ₗ[ℝ] K := L.codRestrict K hk
  have hU : Function.Injective U := fun _ _ h => hi (congrArg Subtype.val h)
  have hr : verticalSpace K D = U.range := by
    ext v
    rw [C.vertical_iff F z D hD]
    exact exists_congr fun a => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have hq := (verticalSpace K D).finrank_quotient_add_finrank
  have hv : Module.finrank ℝ (verticalSpace K D) = Module.finrank ℝ A := by
    rw [hr,LinearMap.finrank_range_of_inj hU]
  rw [hv] at hq
  obtain ⟨P,hP⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := P.toContinuousLinearMap
  have hB : ∀ a, B (R.velocity x a) = a := fun a => DFunLike.congr_fun hP a
  have hb := slice_surjective F x B (R.velocity x)
    (hs.differentiable (by simp) _) ho hk hB
  have h₁ := (fderiv ℝ (fun y => (F y,B y)) x).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hb,finrank_top,Module.finrank_prod] at h₁
  have h₂ := (fderiv ℝ F x).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ho,finrank_top] at h₂
  change Module.finrank ℝ H + Module.finrank ℝ A +
    Module.finrank ℝ (fderiv ℝ (fun y => (F y,B y)) x).ker = _ at h₁
  rw [hdim B hb] at h₁
  change Module.finrank ℝ H + Module.finrank ℝ K = _ at h₂
  change Module.finrank ℝ (K ⧸ verticalSpace K D) = m
  omega

/-- At each point of the uniformising chart the differential of its
lift gives the canonical isomorphism with the kernel modulo the orbit
velocities. The hypotheses on dimension are the ones for the augmented
level equations used to construct the chart. -/
def quotientTangentEquiv : (Fin m → ℝ) ≃ₗ[ℝ]
    ((fderiv ℝ F (C.coords.lift z.val)).ker ⧸
      verticalSpace (fderiv ℝ F (C.coords.lift z.val)).ker D) :=
  C.tangentEquiv hinv F hs hz z (verticalSpace _ D).mkQ
    (fun v hv => (C.vertical_iff F z D hD v).mp ((Submodule.Quotient.mk_eq_zero _).mp hv))
    (C.quotient_finrank hinv F hs hz z D hD ho hi hdim)

theorem quotientTangentEquiv_apply (w : Fin m → ℝ) :
    C.quotientTangentEquiv hinv F hs hz z D hD ho hi hdim w =
      Submodule.Quotient.mk (C.tangentLift F hs hz z w) := rfl

end Cutting.Degeneration.Transport.FiniteSlice

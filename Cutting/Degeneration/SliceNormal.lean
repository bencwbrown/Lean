module

public import Cutting.Degeneration.RegularNormal
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Smooth local normalisation by angular parameters

Let S be a smooth parametrisation of the action near the identity.
Choose a linear observation B that is a left inverse to the orbit
derivative at p. The map (a,x) ↦ (B (S a x), x) has invertible
derivative at (0,p). Its inverse selects the small angle that carries
each nearby point into the affine slice B x = B p.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E A H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Correct a lift of the prescribed equation velocity by a tangent
orbit velocity. This also prescribes the angular observation. -/
theorem slice_surjective (F : E → H) (p : E) (B : E →L[ℝ] A) (V : A → E)
    (hd : DifferentiableAt ℝ F p) (ho : Function.Surjective (fderiv ℝ F p))
    (hk : ∀ a, fderiv ℝ F p (V a) = 0) (hB : ∀ a, B (V a) = a) :
    Function.Surjective (fderiv ℝ (fun x => (F x, B x)) p) := by
  rintro ⟨y,a⟩
  obtain ⟨v,hv⟩ := ho y
  refine ⟨v + V (a - B v),?_⟩
  rw [(hd.hasFDerivAt.prodMk B.hasFDerivAt).fderiv]
  apply Prod.ext
  · change fderiv ℝ F p (v + V (a - B v)) = y
    rw [map_add,hv,hk,add_zero]
  · change B (v + V (a - B v)) = a
    rw [map_add,hB,add_sub_cancel]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]

set_option maxHeartbeats 900000 in
/-- Solve the slice equation smoothly near p. The uniqueness assertion
only concerns sufficiently small angles and points close to p. -/
theorem slice_normal (S : A → E → E)
    (hs : ContDiff ℝ ∞ (fun z : A × E => S z.1 z.2)) (h0 : ∀ x, S 0 x = x)
    (p : E) (B : E →L[ℝ] A) (hB : ∀ a, B (fderiv ℝ (fun a => S a p) 0 a) = a) :
    ∃ u : E → A, u p = 0 ∧ (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ u x) ∧
      (∀ᶠ x in 𝓝 p, B (S (u x) x) = B p) ∧
      (∀ᶠ z : A × E in 𝓝 (0,p), B (S z.1 z.2) = B p → u z.2 = z.1) := by
  let z : A × E := (0,p)
  let g := fun w : A × E => (B (S w.1 w.2),w.2)
  have hg : ContDiff ℝ ∞ g := (B.contDiff.comp hs).prodMk contDiff_snd
  have hd := (hg.differentiable (by simp) z).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ g z) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,v⟩ hv
    have he := hd.snd.unique (ContinuousLinearMap.snd ℝ A E).hasFDerivAt
    have hv' : v = 0 := by
      rw [← show (ContinuousLinearMap.snd ℝ A E) (a,v) = v from rfl,← he]
      exact congrArg Prod.snd hv
    subst v
    have hi := (hasFDerivAt_id (𝕜 := ℝ) (0 : A)).prodMk (hasFDerivAt_const (𝕜 := ℝ) p 0)
    have hsp : DifferentiableAt ℝ (fun a => S a p) 0 :=
      ((hs.comp (show ContDiff ℝ ∞ (fun a : A => (a,p)) from
        contDiff_id.prodMk contDiff_const)).differentiable (by simp)) 0
    have heq := (hd.fst.comp 0 hi).unique (B.hasFDerivAt.comp 0 hsp.hasFDerivAt)
    have h : (fderiv ℝ g z (a,0)).1 = B (fderiv ℝ (fun a => S a p) 0 a) :=
      DFunLike.congr_fun heq a
    rw [hv,hB,Prod.fst_zero] at h
    exact Prod.ext h.symm rfl
  obtain ⟨φ,hz,hφ,_,hi⟩ := regularNormal hg z (LinearMap.injective_iff_surjective.mp hinj)
  have hker (w : A × E) : (φ w).2 = 0 :=
    Subtype.ext (hinj ((φ w).2.property.trans (map_zero _).symm))
  let i := fun x : E => ((B p,x),(0 : (fderiv ℝ g z).ker))
  have hi' : ContDiff ℝ ∞ i := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have he : i p = φ z := by
    refine Prod.ext ?_ (hker z).symm
    rw [hφ z hz]
    simp [i,g,z,h0]
  have ht := hi'.continuous.continuousAt.eventually
    (φ.open_target.eventually_mem (show i p ∈ φ.target by rw [he]; exact φ.map_source hz))
  let u := fun x => (φ.symm (i x)).1
  refine ⟨u,?_,?_,?_,?_⟩
  · unfold u
    rw [he,φ.left_inv hz]
  · filter_upwards [ht] with x hx
    exact ((hi.contDiffAt (φ.open_target.mem_nhds hx)).comp x hi'.contDiffAt).fst
  · filter_upwards [ht] with x hx
    have h : g (φ.symm (i x)) = (B p,x) :=
      (hφ _ (φ.map_target hx)).symm.trans (congrArg Prod.fst (φ.right_inv hx))
    have h₁ : B (S (u x) (φ.symm (i x)).2) = B p := congrArg Prod.fst h
    have h₂ : (φ.symm (i x)).2 = x := congrArg Prod.snd h
    rwa [h₂] at h₁
  · filter_upwards [φ.open_source.eventually_mem hz] with w hw
    intro h
    have he' : i w.2 = φ w := by
      refine Prod.ext ?_ (hker w).symm
      rw [hφ w hw]
      exact Prod.ext h.symm rfl
    unfold u
    rw [he',φ.left_inv hw]

end Cutting.Degeneration.Transport

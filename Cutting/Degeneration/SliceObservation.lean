module

public import Cutting.Degeneration.SliceNormal
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Stabiliser invariant observations

Average a linear left inverse of the infinitesimal orbit map over the
finite stabiliser. Each stabiliser element acts trivially on the orbit
directions because the torus is abelian. Hence averaging preserves the
left inverse property and makes the corresponding affine slice invariant.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E A G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem slice_velocity_fixed (R : E →L[ℝ] E) (S : A → E → E) (p : E)
    (hs : ContDiff ℝ ∞ (fun z : A × E => S z.1 z.2))
    (h : ∀ a, R (S a p) = S a p) (a : A) :
    R (fderiv ℝ (fun v => S v p) 0 a) = fderiv ℝ (fun v => S v p) 0 a := by
  have hd : DifferentiableAt ℝ (fun v => S v p) 0 :=
    ((hs.comp (show ContDiff ℝ ∞ (fun v : A => (v,p)) from
      contDiff_id.prodMk contDiff_const)).differentiable (by simp)) 0
  have he := (R.hasFDerivAt.comp 0 hd.hasFDerivAt).unique
    (hd.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall h))
  exact DFunLike.congr_fun he a

theorem slice_observation [Group G] [FiniteDimensional ℝ E] (R : G → E →L[ℝ] E)
    (hm : ∀ g h x, R (g * h) x = R g (R h x)) (H : Subgroup G) [Finite H]
    (V : A →L[ℝ] E) (hi : Function.Injective V)
    (hf : ∀ g ∈ H, ∀ a, R g (V a) = V a) :
    ∃ B : E →L[ℝ] A, (∀ a, B (V a) = a) ∧ ∀ g ∈ H, ∀ x, B (R g x) = B x := by
  classical
  let _ := Fintype.ofFinite H
  obtain ⟨P,hP⟩ := V.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B : E →ₗ[ℝ] A := (Fintype.card H : ℝ)⁻¹ •
    ∑ g : H, P.comp (R g.val).toLinearMap
  have he (x) : B x = (Fintype.card H : ℝ)⁻¹ • ∑ g : H, P (R g.val x) := by
    simp [B,LinearMap.sum_apply]
  refine ⟨B.toContinuousLinearMap,?_,?_⟩
  · intro a
    change B (V a) = a
    have hpa : P (V a) = a := DFunLike.congr_fun hP a
    rw [he]
    simp only [fun g : H => hf g.val g.property a,hpa,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity)]
  · intro g hg x
    change B (R g x) = B x
    rw [he,he]
    congr 1
    simp_rw [← hm]
    exact Equiv.sum_comp (Equiv.mulRight (⟨g,hg⟩ : H)) (fun k => P (R k.val x))

end Cutting.Degeneration.Transport

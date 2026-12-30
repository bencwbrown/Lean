module

public import Cutting.Degeneration.CentralForm

/-!
# Pullback of the reduced form along arbitrary smooth parametrisations

After the radial change the squared norm is constant on the level.
Its derivative therefore kills the velocities of every parametrisation.
This gives exactly the tangent conditions in the circle pairing theorem.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Cutting.Hypertoric
namespace Cutting.Degeneration.Hopf

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
  {ℓ : ι → ℝ} {c : ι → ℂ} {d : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem central_velocity (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0)
    (g : E → centralLevel κ ℓ c d) {x : E}
    (hg : ContDiffAt ℝ ∞ (fun y => (g y).val) x) (u : E) :
    fderiv ℝ (originalMoment κ ℓ c) (g x).val (fderiv ℝ (fun y => (g y).val) x u) = 0 := by
  let F := radialProduct κ h.2 hc
  let p := fun y => (g y).val
  have he : sq ∘ F ∘ p = fun _ => 2 * (d - realSlack ℓ) :=
    funext fun y => (radial_mem_level h hc (p y)).mpr (g y).property
  have hg' : DifferentiableAt ℝ p x := hg.differentiableAt (by simp)
  have hd := (sq_contDiff.differentiable (by simp) (F (p x))).hasFDerivAt.comp x
    ((F.contDiff.differentiable (by simp) (p x)).hasFDerivAt.comp x hg'.hasFDerivAt)
  rw [he] at hd
  have h₀ := DFunLike.congr_fun (hd.unique (hasFDerivAt_const _ x)) u
  change fderiv ℝ sq (F (p x)) (fderiv ℝ F (p x) (fderiv ℝ p x u)) = 0 at h₀
  rw [sq_fderiv] at h₀
  rw [originalMoment_fderiv h hc]
  exact (mul_eq_zero.mp h₀).resolve_left two_ne_zero

/-- On each affine chart the projective image of a smooth parametrisation
of the level pulls the scaled Fubini–Study form back to the pair form
together with the standard forms on the surviving coordinates. -/
theorem central_pullback (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0)
    (g : E → centralLevel κ ℓ c d) {x : E}
    (hg : ContDiffAt ℝ ∞ (fun y => (g y).val) x)
    (i : Option κ) (hi : centralHomeo κ h hc (orbitMk (g x)) ∈ chartDomain i) (u v : E) :
    let p := fun y => (g y).val
    let w := fun y => chartCoord i (centralHomeo κ h hc (orbitMk (g y)))
    productPlaneForm κ (centralPairForm ℓ c) (p x) ![fderiv ℝ p x u, fderiv ℝ p x v] =
      (d - realSlack ℓ) * fsChart i (w x) ![fderiv ℝ w x u, fderiv ℝ w x v] := by
  intro p w
  have hz : (swapCoord i (radialProduct κ h.2 hc (p x))).1 ≠ 0 :=
    (mk_mem_chartDomain i _ (level_ne_zero (sub_pos.mpr h.1) (levelHomeo κ h hc (g x)))).mp hi
  have hd : ContDiffAt ℝ ∞ (projectCoord h hc i) (p x) :=
    (dehom_contDiffAt i hz).comp (p x) (radialProduct κ h.2 hc).contDiff.contDiffAt
  have hw : w = projectCoord h hc i ∘ p := funext fun y => projectCoord_mk h hc i (g y)
  rw [hw, fderiv_comp x (hd.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  exact central_pairing h hc (g x) i hz _ _
    (central_velocity h hc g hg u) (central_velocity h hc g hg v)

end Cutting.Degeneration.Hopf

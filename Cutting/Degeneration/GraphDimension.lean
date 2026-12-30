module

public import Cutting.Degeneration.GraphPlane

/-!
# Dimension of the regular graph

The velocities of the residual balance range over the whole image of U.
The linearised system is onto, so allowing this variation adds precisely
the rank of U to the dimension of its kernel. Forgetting the redundant
axis component is injective on that space.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ κ : Type} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {W : σ → ι → ℤ} {p : Ambient ι κ} {ℓ : ι → ℝ} {t d : ℝ}

theorem graphPlane_fst_injective (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hL : Function.Injective L) (p : Ambient ι κ) :
    Function.Injective (fun v : graphPlane U L (graphLift hL p) => v.val.1) := by
  have recover (v : graphPlane U L (graphLift hL p)) :
      fderiv ℝ (graphLift hL) p v.val.1 = v.val := by
    apply graphLift_tangent (x := graphLift hL p) hL
    obtain ⟨a,ha⟩ := v.property
    change ((0,0,U a,0),0) = fderiv ℝ (systemMap L) (graphLift hL p) v.val at ha
    rw [systemMap_fderiv] at ha
    rw [wallD_apply]
    exact (congrArg (fun z : Equations ι κ × ℂ => (z.1.1,z.1.2.1)) ha).symm
  intro u v he
  exact Subtype.ext ((recover u).symm.trans ((congrArg (fderiv ℝ (graphLift hL) p) he).trans (recover v)))

private theorem finrank_preimage {X Y : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ X]
    (f : X →ₗ[ℝ] Y) (hf : Function.Surjective f) (P : Submodule ℝ Y) :
    Module.finrank ℝ (P.comap f) = Module.finrank ℝ P + Module.finrank ℝ f.ker := by
  have h := (f.domRestrict (P.comap f)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective hf,
    LinearMap.ker_domRestrict] at h
  have he := (Submodule.submoduleOfEquivOfLe (LinearMap.ker_le_comap f (p := P))).finrank_eq
  exact h.symm.trans (congrArg (Module.finrank ℝ P + ·) he)

theorem graphPlane_dimension [Fintype σ] (hU : Function.Injective U)
    (hL : Function.Injective L) (hp : p ∈ levelAt L ℓ d t) (hr : RegularLevel ℓ d) :
    Module.finrank ℝ (graphPlane U L (graphLift hL p)) =
      Fintype.card σ + verticalDim ι κ := by
  have hg : graphLift hL p ∈ graphJoint L ℓ d :=
    attach_joint (decoder_exists hL).choose_spec hp.1
  obtain ⟨he,ht,_⟩ := (graphJoint_iff _).mp hg
  have hs := joint_surjective (x := graphLift hL p) hr hp.1 he ht
  have hi : Function.Injective (balanceChange κ U) := by
    intro a b hab
    exact hU (congrArg (fun z : Equations ι κ × ℂ => z.1.2.2.1) hab)
  rw [graphPlane,finrank_preimage _ hs,LinearMap.finrank_range_of_inj hi,
    Module.finrank_pi]
  exact congrArg (Fintype.card σ + ·) (vertical_rank _ hs)

end Cutting.Degeneration.Transport

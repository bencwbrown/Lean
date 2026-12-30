module

public import Cutting.Degeneration.SourceContraction
public import Cutting.Degeneration.NondegenerateProj

/-!
# Source generators on the full moment level

The transported rotation preserves the residual balance. Its time
curve is therefore a plot of the compact moment level, so its
velocity is one of the tangent vectors realised by the graph.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
  {L : Axis κ →L[ℂ] (ι → ℂ)} {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {W : σ → ι → ℤ} {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

theorem velocity_reduced (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (hL : Function.Injective L) (a : cutLocus L (affineBalances U lam) d 1)
    (hr : RegularLevel (balance a.val) d) (r : ι → ℝ) (b : Option κ → ℝ) :
    ReducedTangent L W a.val (sourceVelocity hL d ⟨a.val,a.property.1,hr⟩ r b) := by
  let x : regularLocus L d 1 := ⟨a.val,a.property.1,hr⟩
  let p := fun t => regularTurn hL d (centralTime r b t) x
  have hp (t : ℝ) : balance (p t).val ∈ affineBalances U lam := by
    rw [show balance (p t).val = balance x.val from regularTurn_balance hL d _ x]
    exact a.property.2
  let q : ℝ → cutLocus L (affineBalances U lam) d 1 :=
    fun t => ⟨(p t).val,(p t).property.1,hp t⟩
  have hq : (q 0).val = a.val := by
    change (regularTurn hL d (centralTime r b 0) x).val = x.val
    rw [centralTime_zero,regularTurn_one]
  have hd : HasDerivAt (fun t => (q t).val) (sourceVelocity hL d x r b) 0 :=
    sourceVelocity_deriv hL d x r b
  have h := cut_plot_tangent hw q 0 hd.differentiableAt 1
  rwa [hq,fderiv_apply_one_eq_deriv,hd.deriv] at h

variable [DecidableEq σ]

theorem velocity_graph (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L) (a : cutLocus L (affineBalances U lam) d 1)
    (hr : RegularLevel (balance a.val) d) (r : ι → ℝ) (b : Option κ → ℝ) :
    ∃ v : graphPlane U L (graphLift hL a.val),
      v.val.1 = sourceVelocity hL d ⟨a.val,a.property.1,hr⟩ r b := by
  have hv := velocity_reduced hw hL a hr r b
  obtain ⟨ha,hm⟩ := gauge_annihilator (p := a.val)
    (v := sourceVelocity hL d ⟨a.val,a.property.1,hr⟩ r b) hw B hsplit
    (fun u c huc => hv.2.2 _ ⟨u,c,huc,rfl⟩)
  exact graphPlane_mem hL hv.1 hv.2.1 ha hm

end Cutting.Degeneration.Transport

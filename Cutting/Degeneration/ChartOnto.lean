module

public import Cutting.Degeneration.CutDimension
public import Cutting.Degeneration.NondegenerateProj

/-!
# Every chart vector has a representative

The pullback pairing detects the kernel of the chart differential
up to compact directions. Their dimension gives a lower bound on
the rank, equal to the whole dimension of the chart.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

private theorem onto_of_kernel_bound {E F X : Type}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (D : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] X) (hi : Function.Injective P)
    (K : Submodule ℝ X) (hd : Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ K)
    (hk : ∀ u, D u = 0 → P u ∈ K) : Function.Surjective D := by
  let Q := P.domRestrict D.ker
  have hQ : Q.range ≤ K := by
    rintro _ ⟨u,rfl⟩
    exact hk u.val u.property
  have hq : Function.Injective Q := fun _ _ h => Subtype.ext (hi h)
  have h₁ := Submodule.finrank_mono hQ
  rw [LinearMap.finrank_range_of_inj hq] at h₁
  have h₂ := D.finrank_range_add_finrank_ker
  exact LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (D.range.finrank_le.antisymm (by omega)))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ F]
variable {ι σ κ : Type} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]
  {L : Axis κ →L[ℂ] (ι → ℂ)} {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {W : σ → ι → ℤ} {lam : ι → ℤ} {t d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

theorem chart_onto (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L) (a : cutLocus L (affineBalances U lam) d t)
    (hr : RegularLevel (balance a.val) d)
    (hf : Module.finrank ℝ F = 2 * (Fintype.card σ + Fintype.card κ + 1))
    (D : graphPlane U L (graphLift hL a.val) →L[ℝ] F) (Ω : F [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ u v : graphPlane U L (graphLift hL a.val),
      Ω ![D u,D v] = flatForm ι κ ![u.val.1,v.val.1]) :
    Function.Surjective D := by
  let S := graphPlane U L (graphLift hL a.val)
  let P : S →ₗ[ℝ] Ambient ι κ := (LinearMap.fst ℝ (Ambient ι κ) (Axis κ)).comp S.subtype
  have ht (u : S) : ReducedTangent L W a.val u.val.1 := by
    obtain ⟨q,hq,hs,hd⟩ := graphPlane_plot hL a hr
    have he := cut_plot_tangent hw q 0 (hs.differentiableAt (by simp)) u
    rwa [hq,hd] at he
  have hk (u : S) (hu : D u = 0) : P u ∈ gaugePlane W a.val := by
    apply (cut_radical hL hr a.property.1 (ht u)).mp
    intro b hb
    obtain ⟨ha,hm⟩ := gauge_annihilator (p := a.val) (v := b) hw B hsplit
      (fun r c hrc => hb.2.2 _ ⟨r,c,hrc,rfl⟩)
    obtain ⟨v,hv⟩ := graphPlane_mem hL hb.1 hb.2.1 ha hm
    rw [← hv,← h u v]
    exact Ω.map_coord_zero 0 hu
  have hd : Module.finrank ℝ S = Module.finrank ℝ F + Module.finrank ℝ (gaugePlane W a.val) :=
    (cut_dimension hw B hsplit hL a.property.1 hr).trans (by rw [hf])
  exact onto_of_kernel_bound D.toLinearMap P (graphPlane_fst_injective U hL a.val)
    (gaugePlane W a.val) hd hk

end Cutting.Degeneration.Transport

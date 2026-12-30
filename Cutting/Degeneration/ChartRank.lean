module

public import Cutting.Degeneration.CutDimension
public import Cutting.Degeneration.NondegenerateProj

/-!
# Nondegeneracy in the quotient charts

Compose the chart differential with contraction against the chart
form. The pullback identity forces the kernel of this composite to
lie in the compact orbit directions. By the dimension formula its
rank is already the whole dimension of the chart, so contraction
is injective.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

private theorem injective_of_kernel_bound {E F G X : Type}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup G] [Module ℝ G] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (D : E →ₗ[ℝ] F) (T : F →ₗ[ℝ] G) (P : E →ₗ[ℝ] X) (hi : Function.Injective P)
    (K : Submodule ℝ X) (hd : Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ K)
    (hk : ∀ u, T (D u) = 0 → P u ∈ K) : Function.Injective T := by
  let C := T.comp D
  let Q := P.domRestrict C.ker
  have hQ : Q.range ≤ K := by
    rintro _ ⟨u,rfl⟩
    exact hk u.val u.property
  have hq : Function.Injective Q := fun _ _ h => Subtype.ext (hi h)
  have h₁ := Submodule.finrank_mono hQ
  rw [LinearMap.finrank_range_of_inj hq] at h₁
  have h₂ : C.range ≤ T.range := by
    rintro _ ⟨u,rfl⟩
    exact ⟨D u,rfl⟩
  have h₃ := Submodule.finrank_mono h₂
  have h₄ := C.finrank_range_add_finrank_ker
  have h₅ := T.finrank_range_add_finrank_ker
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def contractChart (Ω : F [⋀^Fin 2]→L[ℝ] ℝ) : F →ₗ[ℝ] (F → ℝ) where
  toFun u v := Ω ![u,v]
  map_add' x y := funext fun v => Ω.toAlternatingMap.map_vecCons_add ![v] x y
  map_smul' c x := funext fun v => Ω.toAlternatingMap.map_vecCons_smul ![v] c x

variable [FiniteDimensional ℝ F]
variable {ι σ κ : Type} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]
  {L : Axis κ →L[ℂ] (ι → ℂ)} {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {W : σ → ι → ℤ} {lam : ι → ℤ} {t d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

theorem chart_nondegenerate (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L) (a : cutLocus L (affineBalances U lam) d t)
    (hr : RegularLevel (balance a.val) d)
    (hf : Module.finrank ℝ F = 2 * (Fintype.card σ + Fintype.card κ + 1))
    (D : graphPlane U L (graphLift hL a.val) →L[ℝ] F) (Ω : F [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ u v : graphPlane U L (graphLift hL a.val),
      Ω ![D u,D v] = flatForm ι κ ![u.val.1,v.val.1]) :
    ∀ u : F, (∀ v : F, Ω ![u,v] = 0) → u = 0 := by
  let S := graphPlane U L (graphLift hL a.val)
  let P : S →ₗ[ℝ] Ambient ι κ := (LinearMap.fst ℝ (Ambient ι κ) (Axis κ)).comp S.subtype
  have ht (u : S) : ReducedTangent L W a.val u.val.1 := by
    obtain ⟨q,hq,hs,hd⟩ := graphPlane_plot hL a hr
    have he := cut_plot_tangent hw q 0 (hs.differentiableAt (by simp)) u
    rwa [hq,hd] at he
  have hk (u : S) (hu : contractChart Ω (D u) = 0) : P u ∈ gaugePlane W a.val := by
    apply (cut_radical hL hr a.property.1 (ht u)).mp
    intro b hb
    obtain ⟨ha,hm⟩ := gauge_annihilator (p := a.val) (v := b) hw B hsplit
      (fun r c hrc => hb.2.2 _ ⟨r,c,hrc,rfl⟩)
    obtain ⟨v,hv⟩ := graphPlane_mem hL hb.1 hb.2.1 ha hm
    rw [← hv,← h u v]
    exact congrFun hu (D v)
  have hd : Module.finrank ℝ S = Module.finrank ℝ F + Module.finrank ℝ (gaugePlane W a.val) :=
    (cut_dimension hw B hsplit hL a.property.1 hr).trans (by rw [hf])
  have hi := injective_of_kernel_bound D.toLinearMap (contractChart Ω) P
    (graphPlane_fst_injective U hL a.val) (gaugePlane W a.val) hd hk
  intro u hu
  exact hi ((show contractChart Ω u = 0 from funext hu).trans (map_zero _).symm)

end Cutting.Degeneration.Transport

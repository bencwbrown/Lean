module

public import Cutting.Degeneration.CompactGradientCurves
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Connected.Clopen

/-!
# Dependence on initial data along the whole common time interval

A local continuous solution map transports continuity between nearby
times in either order. The common time interval is convex even when
the individual solution domains have no common open neighbourhood of
its endpoints. Connectedness propagates continuity across that interval.
-/

@[expose] public noncomputable section

open Filter Topology Set Metric
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {X : Type*} [TopologicalSpace X]
variable {x : X} {D : X → Set ℝ} {p : X → ℝ → Model ι κ}

/-- Use the local solution map centred at b to compare the global
trajectories at times r and t. The time difference may have either sign. -/
private theorem propagate_continuity (hL : Function.Injective L) (ℓ : ι → ℝ)
    (ho : ∀ y, IsOpen (D y)) (hc : ∀ y, Convex ℝ (D y))
    (hm : ∀ y, Set.MapsTo (p y) (D y) (domain ι κ))
    (hd : ∀ y, ∀ t ∈ D y, HasDerivAt (p y) (gradientHamiltonian L ℓ (p y t)) t)
    {b : Model ι κ} {δ : ℝ} {P : Model ι κ × ℝ → Model ι κ}
    (hδ : 0 < δ) (hP : ContinuousOn P (ball b δ ×ˢ Ioo (-δ) δ))
    (hsol : ∀ z ∈ ball b δ, P (z, 0) = z ∧ ∀ u ∈ Ioo (-δ) δ,
      HasDerivAt (fun v => P (z, v)) (gradientHamiltonian L ℓ (P (z, u))) u)
    {r t : ℝ} (hr : ∀ y, r ∈ D y) (ht : ∀ y, t ∈ D y)
    (hb : p x r ∈ ball b δ) (htr : t - r ∈ Ioo (-δ) δ)
    (hp : ContinuousAt (fun y => p y r) x) : ContinuousAt (fun y => p y t) x := by
  have h₁ : ContinuousAt P (p x r, t - r) :=
    hP.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hb, htr⟩)
  have h₂ : ContinuousAt (fun y => P (p y r, t - r)) x :=
    h₁.comp (f := fun y => (p y r, t - r)) (hp.prodMk continuousAt_const)
  refine h₂.congr ?_
  filter_upwards [hp.preimage_mem_nhds (isOpen_ball.mem_nhds hb)] with y hy
  let S := Ioo (-δ) δ ∩ (fun u => u + r) ⁻¹' D y
  have hSo : IsOpen S := isOpen_Ioo.inter ((ho y).preimage (continuous_id.add continuous_const))
  have hSc : Convex ℝ S := (convex_Ioo _ _).inter ((hc y).translate_preimage_left r)
  have h₀ : 0 ∈ S := ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, by simp [hr y]⟩
  have hS : t - r ∈ S := ⟨htr, by simp [ht y]⟩
  have he : Set.EqOn (fun u => p y (u + r)) (fun u => P (p y r, u)) S :=
    gradientCurve_unique hL ℓ hSo hSc.isPreconnected (fun _ hu => hm y hu.2)
      (fun u hu => (hd y (u + r) hu.2).comp_add_const u r)
      (fun u hu => (hsol _ hy).2 u hu.1) h₀ (by rw [zero_add, (hsol _ hy).1])
  simpa only [sub_add_cancel] using (he hS).symm

/-- Any family of solutions that depends continuously on the starting
data at time zero does so at every other common time T. The parameter
space X may itself be a subspace, for instance a joint level. -/
theorem gradientCurve_continuousAt (hL : Function.Injective L) (ℓ : ι → ℝ)
    (ho : ∀ y, IsOpen (D y)) (hc : ∀ y, Convex ℝ (D y))
    (hm : ∀ y, Set.MapsTo (p y) (D y) (domain ι κ))
    (hd : ∀ y, ∀ t ∈ D y, HasDerivAt (p y) (gradientHamiltonian L ℓ (p y t)) t)
    (hz : ∀ y, 0 ∈ D y) (hp : ContinuousAt (fun y => p y 0) x)
    {T : ℝ} (ht : ∀ y, T ∈ D y) : ContinuousAt (fun y => p y T) x := by
  let A := fun t => ContinuousAt (fun y => p y t) x
  have hs : IsPreconnected (⋂ y, D y) := (convex_iInter hc).isPreconnected
  suffices h : A 0 → A T from h hp
  refine hs.induction₂' (fun r t => A r → A t) ?_ (fun _ _ _ _ _ _ h g => g ∘ h)
    (mem_iInter.mpr hz) (mem_iInter.mpr ht)
  intro r hr
  have hr' := mem_iInter.mp hr
  obtain ⟨δ, P, hδ, hP, _, hsol⟩ := localContinuousGradientCurves hL ℓ (hm x (hr' x))
  have hB := ball_mem_nhds (p x r) hδ
  have hnear : ∀ᶠ t in 𝓝 r, p x t ∈ ball (p x r) δ :=
    (hd x r (hr' x)).continuousAt.preimage_mem_nhds hB
  filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds r hδ)] with t ht' hb hdist
  have htr : t - r ∈ Ioo (-δ) δ := abs_lt.mp (by rwa [← Real.dist_eq])
  have hrt : r - t ∈ Ioo (-δ) δ := abs_lt.mp (by rwa [← Real.dist_eq, dist_comm])
  exact ⟨propagate_continuity hL ℓ ho hc hm hd hδ hP hsol hr'
      (mem_iInter.mp ht') (mem_ball_self hδ) htr,
    propagate_continuity hL ℓ ho hc hm hd hδ hP hsol (mem_iInter.mp ht') hr' hb hrt⟩

end Cutting.Degeneration.Transport

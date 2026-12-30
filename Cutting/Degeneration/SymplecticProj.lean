module

public import Cutting.Degeneration.RegularComparison
public import Cutting.Degeneration.RegularPlot
public import Cutting.Degeneration.RegularCutHomeo

/-!
# Transport on regular Proj plots

Use local lifts to compute the differential in both directions.
The equality on the varying-balance locus follows from the
pullback calculation upstairs, before fixing any residual moment.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {A : ι → Fin n → ℂ}
  {c : ι → ℂ} {R : (ι → ℂ) →L[ℂ] Axis (Fin n)} {t : ℝ}
variable {M : Type} [AddCommGroup M] {P : ι → ι → ℤ} {D : M →+ (ι → ℤ)} {lam : ι → ℤ}
  {E : Set (ι → ℝ)} {K : Subgroup (ι → Circle)}
variable {d : ℕ} {H : CutFrame L A c R}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}

variable [Nonempty ι]
variable {F : ℝ → cutLocus L E d 1 → Ambient ι (Fin n)} {c' : ι → ℂ}
  {hL : Function.Injective L} {haxis : L (1,0) = c'} {hc : ∀ i, c' i ≠ 0}
  {T : CutFlow L E d F} {f : CutOrbit L E d 1 K → CutOrbit L E d 0 K}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- The regular set here is an open set of complex Proj points. -/
def FibreComparison.regular (e : FibreComparison H D lam d E K t) :
    Set (AnalyticCut A D lam d t) := e.proj.symm ⁻¹' regularCut L E d t K

omit [Nonempty ι] in
theorem FibreComparison.isOpen_regular (e : FibreComparison H D lam d E K t) :
    IsOpen e.regular :=
  (isOpen_regularCut L E d t K).preimage e.proj.symm.continuous

/-- The smoothness equivalence tests both the forward and inverse
directions, including plots not known in advance to be continuous. -/
structure SymplecticProj (e₁ : FibreComparison H D lam d E K 1)
    (e₀ : FibreComparison H D lam d E K 0)
    (g : AnalyticCut A D lam d 1 → AnalyticCut A D lam d 0) : Prop where
  preimage : g ⁻¹' e₀.regular = e₁.regular
  bijective : BijOn g e₁.regular e₀.regular
  plots : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V → AnalyticCut A D lam d 1) (x : V), a x ∈ e₁.regular →
    (SmoothCutAt (g ∘ a) x ↔ SmoothCutAt a x) ∧
    (SmoothCutAt a x → quotientForm e₀.projEval (g ∘ a) x = quotientForm e₁.projEval a x)

theorem CutTransport.compared_plot (hf : CutTransport hL haxis hc K T f)
    (hu : CutUnique L E d)
    {e₁ : FibreComparison H D lam d E K 1} {e₀ : FibreComparison H D lam d E K 0}
    (a : V → CutOrbit L E d 1 K)
    (hr : a x ∈ regularCut L E d 1 K)
    (h₁ : RegularComparisonAt e₁ a x) (h₀ : RegularComparisonAt e₀ (f ∘ a) x) :
    (SmoothCutAt (e₀.proj ∘ f ∘ a) x ↔ SmoothCutAt (e₁.proj ∘ a) x) ∧
    (SmoothCutAt (e₁.proj ∘ a) x →
      quotientForm e₀.projEval (e₀.proj ∘ f ∘ a) x = quotientForm e₁.projEval (e₁.proj ∘ a) x) := by
  have ha : ∀ u, f u ∈ regularCut L E d 0 K ↔ u ∈ regularCut L E d 1 K := by
    intro u
    rw [← T.regularCut_preimage hL haxis hc K hf.represents]
    rfl
  have forward (h : SmoothCutAt (e₁.proj ∘ a) x) :
      SmoothCutAt (e₀.proj ∘ f ∘ a) x ∧
      quotientForm e₀.projEval (e₀.proj ∘ f ∘ a) x = quotientForm e₁.projEval (e₁.proj ∘ a) x := by
    obtain ⟨p,hp,he⟩ := h₁.proj_smooth.mp h
    have hr' := (cutMk_mem_regularCut K (p x)).mp (by rwa [he.self_of_nhds])
    obtain ⟨q,hq,hq',hform⟩ := hf.regular_plot p hr' hp
    have he' : ∀ᶠ y in 𝓝 x, cutMk K (q y) = (f ∘ a) y := by
      filter_upwards [hq',he] with y hy hey
      exact hy.trans (congrArg f hey)
    refine ⟨h₀.proj_smooth.mpr ⟨q,hq,he'⟩,?_⟩
    rw [(h₀.pullback q hq he').2.2.self_of_nhds, (h₁.pullback p hp he).2.2.self_of_nhds]
    apply twoForm_ext
    intro u v
    rw [liftForm_apply,liftForm_apply]
    exact hform u v
  refine ⟨⟨?_,fun h => (forward h).1⟩,fun h => (forward h).2⟩
  intro h
  obtain ⟨p,hp,he⟩ := h₀.proj_smooth.mp h
  have hr' := (cutMk_mem_regularCut K (p x)).mp (by
    rw [he.self_of_nhds]
    exact (ha _).mpr hr)
  obtain ⟨q,hq,hq',_⟩ := hf.reverse_plot p hr' hp
  have hc' : ContinuousAt p x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hp.continuousAt
  have ho : ∀ᶠ y in 𝓝 x, cutMk K (p y) ∈ regularCut L E d 0 K :=
    ((continuous_cutMk K).continuousAt.comp hc').eventually
      ((isOpen_regularCut L E d 0 K).eventually_mem hr')
  refine h₁.proj_smooth.mpr ⟨q,hq,?_⟩
  filter_upwards [hq',he,ho] with y hy hey hoy
  exact T.regularCut_injOn hL hu haxis hc K hf.represents
    ((ha _).mp (by rw [hy]; exact hoy))
    ((ha (a y)).mp (show (f ∘ a) y ∈ regularCut L E d 0 K by rw [← hey]; exact hoy))
    (hy.trans hey)

/-- Quantify over all real normed parameter spaces. -/
def RegularComparison (e : FibreComparison H D lam d E K t) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V → CutOrbit L E d t K) (x : V), a x ∈ regularCut L E d t K →
      RegularComparisonAt e a x

/-- Any endpoint map satisfying the representative formula in
`theorem31_proj` has the same symplectic comparison. -/
theorem CutTransport.symplectic_proj (hf : CutTransport hL haxis hc K T f)
    (hu : CutUnique L E d)
    {e₁ : FibreComparison H D lam d E K 1} {e₀ : FibreComparison H D lam d E K 0}
    (h₁ : RegularComparison e₁) (h₀ : RegularComparison e₀)
    {g : AnalyticCut A D lam d 1 → AnalyticCut A D lam d 0}
    (hg : ∀ p, g (e₁.proj (cutMk K p)) = e₀.proj (cutMk K (T.toCentral hL haxis hc p))) :
    SymplecticProj e₁ e₀ g := by
  have hm (u) : g (e₁.proj u) = e₀.proj (f u) := by
    obtain ⟨p,rfl⟩ := cutMk_surjective K u
    rw [hg,hf.represents]
  have he (b) : e₀.proj.symm (g b) = f (e₁.proj.symm b) := by
    apply e₀.proj.injective
    rw [e₀.proj.apply_symm_apply,← hm,e₁.proj.apply_symm_apply]
  have hr (b) : g b ∈ e₀.regular ↔ b ∈ e₁.regular := by
    simp only [FibreComparison.regular,mem_preimage,he]
    exact Set.ext_iff.mp (T.regularCut_preimage hL haxis hc K hf.represents) _
  refine ⟨Set.ext hr,⟨fun b hb => (hr b).mpr hb,?_,?_⟩,?_⟩
  · intro u hu' v hv huv
    apply e₁.proj.symm.injective
    apply T.regularCut_injOn hL hu haxis hc K hf.represents hu' hv
    rw [← he,← he,huv]
  · intro v hv
    obtain ⟨u,hu'⟩ := hf.onto (e₀.proj.symm v)
    have h : g (e₁.proj u) = v := by rw [hm,hu',e₀.proj.apply_symm_apply]
    exact ⟨e₁.proj u,(hr _).mp (by rw [h]; exact hv),h⟩
  intro X _ _ a x h
  let b := e₁.proj.symm ∘ a
  have h' : f (b x) ∈ regularCut L E d 0 K := by
    change b x ∈ f ⁻¹' regularCut L E d 0 K
    rw [T.regularCut_preimage hL haxis hc K hf.represents]
    exact h
  have hp := hf.compared_plot hu b h (h₁ b x h) (h₀ (f ∘ b) x h')
  have ha : e₁.proj ∘ b = a := funext fun y => e₁.proj.apply_symm_apply (a y)
  have hb : e₀.proj ∘ f ∘ b = g ∘ a := by
    funext y
    exact (hm (b y)).symm.trans (congrArg g (congrFun ha y))
  rwa [ha,hb] at hp

end Cutting.Degeneration.Transport

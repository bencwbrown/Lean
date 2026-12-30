module

public import Cutting.Degeneration.LiftRatios
public import Cutting.Degeneration.RegularDual
public import Cutting.Degeneration.RebalanceRows
public import Cutting.Degeneration.RegularCut

/-!
# Smooth structure of the fibre comparison

On the regular locus, smoothness in all the affine Proj coordinates
is equivalent to a smooth local lift to the compact moment level.
The lift can pass through an arbitrary representative, independently
of the behaviour of the residual balance along the plot.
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

set_option backward.isDefEq.respectTransparency.types false

variable (hw : CutWeights P D lam E K)
  (hid : ∀ j k, ∑ i, P j i * P i k = P j k)
  (e : FibreComparison H D lam d E K t)

include hw hid in
theorem smooth_lift_through (p : V → cutLocus L E d t)
    (hr : RegularLevel (balance (p x).val) d)
    (hs : SmoothCutAt (fun y => e.proj (cutMk K (p y))) x) :
    ∃ q : V → cutLocus L E d t, q x = p x ∧ ContDiffAt ℝ ∞ (fun y => (q y).val) x ∧
      ∀ y, cutMk K (q y) = cutMk K (p y) := by
  let z := fun y => (cutArray 1 (p y)).val
  have hph : physical t (z x) = (p x).val := physical_cutArray _ _
  obtain ⟨B,hB⟩ := regular_dual P lam d t (z x) (by rwa [hph])
    (by rw [hph]; exact (p x).property.1.1.2.2) hid
  have hb : ∀ y, Balanced (rows n P lam d) (z y) := fun y => hw.cut_balanced 1 (p y)
  have hrat : SmoothRatios (rows n P lam d) z x := hw.smooth_ratios e p hs
  obtain ⟨a,ha,hd,he⟩ := hrat.local_orbits hB hb (fun _ => rfl)
    (local_rebalance_rows _ _ (hb x) hB.detects)
  exact hw.smooth_orbit_lift p a ha hd he

include hw hid in
theorem smooth_proj_iff {f : V → CutOrbit L E d t K} (hr : f x ∈ regularCut L E d t K) :
    SmoothCutAt (e.proj ∘ f) x ↔ CutLiftAt K f x := by
  refine ⟨fun hs => ?_,e.smooth_proj⟩
  choose p hp using fun y => cutMk_surjective K (f y)
  have hreg : RegularLevel (balance (p x).val) d :=
    (cutMk_mem_regularCut K _).mp (by rwa [hp])
  have hs' : SmoothCutAt (fun y => e.proj (cutMk K (p y))) x := by
    simp only [hp]
    exact hs
  obtain ⟨q,_,hq,he⟩ := smooth_lift_through hw hid e p hreg hs'
  exact ⟨q,hq,Eventually.of_forall fun y => (he y).trans (hp y)⟩

/-- Smoothness tested directly on the semistable affine variety. -/
def CutFrame.gitLiftAt (H : CutFrame L A c R) (f : V → H.GIT D lam d t) (x : V) : Prop :=
  ∃ a : V → H.semistableSet D lam d t,
    ContDiffAt ℝ ∞ (fun y => H.representative (a y)) x ∧
    ∀ᶠ y in 𝓝 x, Quotient.mk _ (a y) = f y

theorem FibreComparison.smooth_git_proj {f : V → H.GIT D lam d t}
    (hs : H.gitLiftAt f x) : SmoothCutAt (e.gitProj ∘ f) x := by
  obtain ⟨p,hp,he⟩ := hs
  refine projSmoothAt_of_eval (R := CutRing A D lam d t) (cutGrade A D lam d t)
    (e.gitProj ∘ f) (fun y => H.value D lam d (p y).val)
    (fun y => (p y).property.2) ?_ ?_
  · filter_upwards [he] with y hy
    rw [Function.comp_apply,← hy]
    rfl
  exact H.smooth_value (fun y => (p y).val) hp (fun y => (p y).property.1)

include hw hid in
theorem smooth_git_iff {f : V → CutOrbit L E d t K} (hr : f x ∈ regularCut L E d t K) :
    H.gitLiftAt (e.git ∘ f) x ↔ CutLiftAt K f x := by
  constructor
  · intro h
    apply (smooth_proj_iff hw hid e hr).mp
    have h' := e.smooth_git_proj h
    have he : e.gitProj ∘ e.git ∘ f = e.proj ∘ f := by
      funext y
      simp [FibreComparison.git]
    rwa [he] at h'
  rintro ⟨p,hp,ha⟩
  let q := fun y => (⟨cutArray 1 (p y),e.semistable (p y)⟩ : H.semistableSet D lam d t)
  have he : (fun y => H.representative (q y)) = fun y => (p y).val :=
    funext fun y => physical_cutArray 1 (p y)
  refine ⟨q,by rwa [he],?_⟩
  filter_upwards [ha] with y hy
  rw [Function.comp_apply,← hy,e.git_mk]

end Cutting.Degeneration.Transport

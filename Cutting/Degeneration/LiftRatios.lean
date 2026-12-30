module

public import Cutting.Degeneration.SmoothEvaluation
public import Cutting.Degeneration.SmoothGauge
public import Cutting.Degeneration.CutActions

/-!
# Recovering the compact lift from homogeneous ratios

Start with any representatives of a plot, with the representative at
the base point prescribed. The Laurent slice and local rebalancing
give a smooth array in the same compact orbit. This makes it possible
to choose the local lift through the prescribed representative.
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
set_option maxHeartbeats 700000

theorem CutWeights.smooth_ratios (hw : CutWeights P D lam E K)
    (e : FibreComparison H D lam d E K t)
    (p : V → cutLocus L E d t)
    (hs : SmoothCutAt (fun y => e.proj (cutMk K (p y))) x) :
    SmoothRatios (rows n P lam d) (fun y => (cutArray 1 (p y)).val) x := by
  intro u w hu hw' hd hn
  obtain ⟨a,ha,α,hα⟩ := hw.section H t hu
  obtain ⟨b,hb,β,hβ⟩ := hw.section H t hw'
  rw [hd] at ha
  have h1 (y) : monoValue u (cutArray 1 (p y)).val = α * H.character D lam d (p y) a :=
    hα _
  have h2 (y) : monoValue w (cutArray 1 (p y)).val = β * H.character D lam d (p y) b :=
    hβ _
  rw [h2] at hn
  obtain ⟨hβ',hb'⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hne,hr⟩ := hs (fun y => H.character D lam d (p y)) (fun y => (e.semistable (p y)).2)
    (Eventually.of_forall fun y => e.eval_point (p y)) _ a ha b hb hb'
  constructor
  · filter_upwards [hne] with y hy
    rw [h2]
    exact mul_ne_zero hβ' hy
  simp only [h1,h2,← div_mul_div_comm]
  exact contDiffAt_const.mul hr

theorem CutWeights.smooth_orbit_lift (hw : CutWeights P D lam E K)
    (p : V → cutLocus L E d t) (z : V → ArrayPoint ι n)
    (hz : z x = (cutArray 1 (p x)).val) (hd : ContDiffAt ℝ ∞ z x)
    (he : ∀ᶠ y in 𝓝 x, ∃ u : Option ι → Circle, ∀ i : Position ι n, z y (some i) =
      ((∏ j, u j ^ rows n P lam d j (some i) : Circle) : ℂ) * (cutArray 1 (p y)).val (some i)) :
    ∃ q : V → cutLocus L E d t, q x = p x ∧ ContDiffAt ℝ ∞ (fun y => (q y).val) x ∧
      ∀ y, cutMk K (q y) = cutMk K (p y) := by
  classical
  have hlocal : ∀ᶠ y in 𝓝 x, ∃ a : cutLocus L E d t,
      a.val = physical t (z y) ∧ cutMk K a = cutMk K (p y) := by
    filter_upwards [he] with y hy
    obtain ⟨u,hu⟩ := hy
    let b := ((∏ j, u j ^ rows n P lam d j none : Circle) : ℂ)
    let w := setTag b (z y)
    have hs : ∀ i, w i = ((∏ j, u j ^ rows n P lam d j i : Circle) : ℂ) *
        (cutArray 1 (p y)).val i := by
      rintro (_|i)
      · exact (mul_one b).symm
      exact hu i
    obtain ⟨r,hr,γ,hrot⟩ := hw.scaling_orbit d t _ w ⟨u,hs⟩
    rw [physical_cutArray] at hrot
    let a := phaseCut (r,γ,γ) (p y)
    exact ⟨a,hrot,((cutMk_eq K _ _).mpr ⟨r,hr,γ,rfl⟩).symm⟩
  let Q := fun y (a : cutLocus L E d t) =>
    a.val = physical t (z y) ∧ cutMk K a = cutMk K (p y)
  let q := fun y => if h : ∃ a, Q y a then h.choose else p y
  have hq (y) (h : ∃ a, Q y a) : Q y (q y) := by
    unfold q
    rw [dite_eq_left h]
    exact h.choose_spec
  have ha : (fun y => (q y).val) =ᶠ[𝓝 x] fun y => physical t (z y) :=
    hlocal.mono fun y h => (hq y h).1
  have hphys : ContDiffAt ℝ ∞ (fun y => physical t (z y)) x := by
    unfold physical
    exact contDiffAt_const.prodMk ((contDiffAt_pi.mpr fun _ => contDiffAt_pi.mp hd _).prodMk
      ((contDiffAt_pi.mpr fun _ => contDiffAt_pi.mp hd _).prodMk
        ((contDiffAt_pi.mpr fun _ => contDiffAt_pi.mp hd _).prodMk (contDiffAt_pi.mp hd _))))
  refine ⟨q,Subtype.ext ?_,hphys.congr_of_eventuallyEq ha,fun y => ?_⟩
  · exact ha.self_of_nhds.trans ((congrArg (physical t) hz).trans (physical_cutArray _ _))
  by_cases h : ∃ a, Q y a
  · exact (hq y h).2
  simp only [q,dite_eq_right h]

end Cutting.Degeneration.Transport

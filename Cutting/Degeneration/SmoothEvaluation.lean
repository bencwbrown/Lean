module

public import Cutting.Degeneration.ProjSmooth
public import Cutting.Degeneration.Theorem31GIT

/-!
# Smoothness of evaluation in homogeneous coordinates

The algebraic coordinates are smooth functions of the physical ones,
including at both endpoints. Testing homogeneous ratios therefore sees
any smoothly parametrised piece of the compact level.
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

open AddMonoidAlgebra

set_option backward.isDefEq.respectTransparency.types false

omit [Fintype ι] in
private theorem product_smooth_at {α : Type} [Fintype α]
    (f : V → α → ℂ) (m : α → ℕ) (h : ∀ i, ContDiffAt ℝ ∞ (fun y => f y i) x) :
    ContDiffAt ℝ ∞ (fun y => ∏ i, f y i ^ m i) x := by
  classical
  suffices ∀ s : Finset α, ContDiffAt ℝ ∞ (fun y => ∏ i ∈ s, f y i ^ m i) x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((h i).pow _).mul ih

theorem CutFrame.smooth_value (H : CutFrame L A c R) (p : V → pointsAt L t)
    (hp : ContDiffAt ℝ ∞ (fun y => physical t (p y).val) x)
    (hb : ∀ y, (p y).val none = 1) (a : CutRing A D lam d t) :
    ContDiffAt ℝ ∞ (fun y => H.value D lam d (p y) a) x := by
  let z := fun y => pairCoords c (physical t (p y).val)
  let q := fun y => slotCoords R (physical t (p y).val)
  have hz (i) : ContDiffAt ℝ ∞ (fun y => z y i) x := by
    cases i with
    | inl i => exact contDiffAt_pi.mp hp.snd.fst i
    | inr i => exact (contDiffAt_pi.mp hp.snd.snd.fst i).div_const _
  have hq (j) : ContDiffAt ℝ ∞ (fun y => q y j) x := by
    have hr : ContDiffAt ℝ ∞ (fun y => R (products (physical t (p y).val))) x :=
      (R.restrictScalars ℝ).contDiff.contDiffAt.comp x
        ((products_smooth.restrict_scalars ℝ).contDiffAt.comp x hp)
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => ?_) k) j <;>
      simp only [q,slotCoords,Fin.cons_zero,Fin.cons_succ,Pi.add_apply]
    · exact hr.fst
    · exact hp.snd.snd.snd.snd
    · exact (contDiffAt_pi.mp hr.snd _).add (contDiffAt_pi.mp hp.snd.snd.snd.fst _)
  suffices ∀ b : Tagged (axis A (t : ℂ)),
      ContDiffAt ℝ ∞ (fun y => H.eval (p y) b) x from this a.val
  intro b
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; exact contDiffAt_const
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | single m v =>
    induction v using pair_raw_induction (axis A (t : ℂ)) with
    | add u v hu hv => simp only [single_add,map_add]; exact hu.add hv
    | term e k b =>
      simp only [← smul_single,map_smul,eval,pairPoint_raw,hb]
      exact (contDiffAt_const (c := b)).smul
        (((product_smooth_at z e hz).mul (product_smooth_at q k hq)).mul
          (contDiffAt_const (c := (1 : ℂ) ^ m)))

theorem CutFrame.smooth_character (H : CutFrame L A c R) (p : V → cutLocus L E d t)
    (hp : ContDiffAt ℝ ∞ (fun y => (p y).val) x) (a : CutRing A D lam d t) :
    ContDiffAt ℝ ∞ (fun y => H.character D lam d (p y) a) x := by
  refine H.smooth_value (fun y => cutArray 1 (p y)) ?_ (fun _ => rfl) a
  simp only [physical_cutArray]
  exact hp

abbrev SmoothCutAt (f : V → AnalyticCut A D lam d t) (x : V) :=
  ProjSmoothAt (R := CutRing A D lam d t) (cutGrade A D lam d t) f x

/-- Germs of plots of the quotient tested on the original moment level. -/
def CutLiftAt {d : ℝ} (K : Subgroup (ι → Circle)) (f : V → CutOrbit L E d t K) (x : V) : Prop :=
  ∃ p : V → cutLocus L E d t, ContDiffAt ℝ ∞ (fun y => (p y).val) x ∧
    ∀ᶠ y in 𝓝 x, cutMk K (p y) = f y

namespace FibreComparison

variable (e : FibreComparison H D lam d E K t)

theorem eval_point (p : cutLocus L E d t) :
    conePoint (K := ℂ) (R := CutRing A D lam d t) (cutGrade A D lam d t)
      (H.character D lam d p) (e.semistable p).2 = (e.proj (cutMk K p)).point := by
  rw [e.proj_mk]
  rfl

theorem smooth_proj {f : V → CutOrbit L E d t K} (h : CutLiftAt K f x) :
    SmoothCutAt (e.proj ∘ f) x := by
  obtain ⟨p,hp,ha⟩ := h
  refine projSmoothAt_of_eval (R := CutRing A D lam d t) (cutGrade A D lam d t)
    (e.proj ∘ f) (fun y => H.character D lam d (p y))
    (fun y => (e.semistable (p y)).2) ?_ (H.smooth_character p hp)
  filter_upwards [ha] with y hy
  rw [e.eval_point,hy]
  rfl

end FibreComparison

end Cutting.Degeneration.Transport

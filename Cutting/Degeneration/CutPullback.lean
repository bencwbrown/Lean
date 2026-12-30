module

public import Cutting.Degeneration.CutVertical
public import Cutting.Degeneration.PhaseRate
public import Cutting.Degeneration.CutActions
public import Cutting.Degeneration.CutGauge
import Mathlib.Tactic.Ring

/-!
# The reduced pairing is independent of the lift on the regular locus

Allow the residual balance to vary. Two local lifts of the same
plot differ by a variable phase. On differentiating, each extra
term is vertical. The moment equations kill these terms and the
frozen rotation preserves the ambient form.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology Set
namespace Cutting.Degeneration.Transport

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Gauge

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {x : V}

private theorem gauge_product {p q f : V → ℂ} {P Q : V →L[ℝ] ℂ}
    (hp : HasFDerivAt p P x) (hq : HasFDerivAt q Q x)
    (hf : DifferentiableAt ℝ f x) (hf₀ : ∀ y, Complex.normSq (f y) = 1)
    (he : ∀ᶠ y in 𝓝 x, f y * p y = q y) (u : V) :
    Q u = f x * P u + Complex.I * (phaseRate f x u : ℂ) * q x := by
  have hv := DFunLike.congr_fun ((hf.hasFDerivAt.mul hp).unique
    (hq.congr_of_eventuallyEq he)) u
  change f x * P u + p x * fderiv ℝ f x u = Q u at hv
  rw [← hv,phaseRate_deriv hf hf₀,← he.self_of_nhds]
  ring

theorem gauge_derivative (p q : V → Ambient ι κ) (r : V → ι → Circle) (g : V → Circle)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hr : ∀ i, DifferentiableAt ℝ (fun y => (r y i : ℂ)) x)
    (hg : DifferentiableAt ℝ (fun y => (g y : ℂ)) x)
    (he : ∀ᶠ y in 𝓝 x, rotateAmbient κ (fun i => r y i) (g y) (g y) (p y) = q y)
    (u : V) :
    fderiv ℝ q x u =
      rotateAmbient κ (fun i => r x i) (g x) (g x) (fderiv ℝ p x u) +
        gaugeVelocity (q x) (fun i => phaseRate (fun y => (r y i : ℂ)) x u)
          (phaseRate (fun y => (g y : ℂ)) x u) := by
  have h₁ := hp.hasFDerivAt
  have h₂ := hq.hasFDerivAt
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
    (Prod.ext (funext fun j => ?_) ?_)))
  · have ht : (fun y => (p y).1) =ᶠ[𝓝 x] fun y => (q y).1 :=
      he.mono fun _ hy => by
        have htime := congrArg Prod.fst hy
        exact htime
    change (fderiv ℝ q x u).1 = (fderiv ℝ p x u).1 + 0
    rw [add_zero]
    exact DFunLike.congr_fun ((h₂.fst.congr_of_eventuallyEq ht).unique h₁.fst) u
  · exact gauge_product (hasFDerivAt_pi'.mp h₁.snd.fst i) (hasFDerivAt_pi'.mp h₂.snd.fst i)
      (hr i) (fun _ => Circle.normSq_coe _) (he.mono fun _ hy => congrArg (fun a => a.2.1 i) hy) u
  · have hh : DifferentiableAt ℝ (fun y => (g y : ℂ) / r y i) x :=
      by simp only [div_eq_mul_inv]; exact hg.mul ((hr i).inv (Circle.coe_ne_zero _))
    have hn (y : V) : Complex.normSq ((g y : ℂ) / r y i) = 1 := by
      rw [Complex.normSq_div,Circle.normSq_coe,Circle.normSq_coe,div_one]
    have hv := gauge_product (hasFDerivAt_pi'.mp h₁.snd.snd.fst i)
      (hasFDerivAt_pi'.mp h₂.snd.snd.fst i) hh hn
      (he.mono fun _ hy => congrArg (fun a => a.2.2.1 i) hy) u
    rw [phaseRate_div hg (hr i) (Circle.coe_ne_zero _) (Circle.coe_ne_zero _),
      Complex.ofReal_sub,mul_sub] at hv
    exact hv
  · exact gauge_product (hasFDerivAt_pi'.mp h₁.snd.snd.snd.fst j)
      (hasFDerivAt_pi'.mp h₂.snd.snd.snd.fst j) hg (fun _ => Circle.normSq_coe _)
      (he.mono fun _ hy => congrArg (fun a => a.2.2.2.1 j) hy) u
  · exact gauge_product h₁.snd.snd.snd.snd h₂.snd.snd.snd.snd hg
      (fun _ => Circle.normSq_coe _) (he.mono fun _ hy => congrArg (fun a => a.2.2.2.2) hy) u

omit [Fintype ι] in
private theorem gauge_rotation_apply (r : ι → Circle) (g : Circle) (p : Ambient ι κ) :
    rotateAmbient κ (fun i => r i) g g p =
      (p.1,fun i => (r i : ℂ) * p.2.1 i,fun i => (g : ℂ) / r i * p.2.2.1 i,
        (fun j => (g : ℂ) * p.2.2.2.1 j),(g : ℂ) * p.2.2.2.2) := rfl

theorem flatForm_gauge (r : ι → Circle) (g : Circle) (a b : Ambient ι κ) :
    flatForm ι κ ![rotateAmbient κ (fun i => r i) g g a,
      rotateAmbient κ (fun i => r i) g g b] = flatForm ι κ ![a,b] := by
  simp only [flatForm_apply, gauge_rotation_apply,planeDet_mul,Complex.normSq_div,
    Circle.normSq_coe,div_one,one_mul]

end Gauge

variable {ι σ κ : Type} [Fintype ι] [Fintype σ] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {d t : ℝ} {x : V}
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {W : σ → ι → ℤ}

theorem cut_pullback_eq (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (p q : V → cutLocus L (affineBalances U lam) d t)
    (hr : RegularLevel (balance (p x).val) d)
    (hp : DifferentiableAt ℝ (fun y => (p y).val) x)
    (hq : DifferentiableAt ℝ (fun y => (q y).val) x)
    (he : ∀ᶠ y in 𝓝 x, cutMk (phaseMap W).ker (p y) = cutMk (phaseMap W).ker (q y))
    (u v : V) :
    flatForm ι κ ![fderiv ℝ (fun y => (p y).val) x u,fderiv ℝ (fun y => (p y).val) x v] =
      flatForm ι κ ![fderiv ℝ (fun y => (q y).val) x u,fderiv ℝ (fun y => (q y).val) x v] := by
  obtain ⟨r,g,hK,heq,hg,hr'⟩ := cut_gauge _ p q hr hp hq he
  let R := rotateAmbient κ (fun i => r x i) (g x) (g x)
  let a := fun y => phaseCut (r x,g x,g x) (p y)
  let P := fun y => (p y).val
  let Q := fun y => (q y).val
  let B := fun y => (a y).val
  let s := fun w i => phaseRate (fun y => (r y i : ℂ)) x w
  let c := fun w => phaseRate (fun y => (g y : ℂ)) x w
  have hs (w : V) (j : σ) : ∑ i, (W j i : ℝ) * s w i = 0 :=
    phaseRate_ker W r hr' hK w j
  have ha : B x = Q x := heq.self_of_nhds
  have hb : DifferentiableAt ℝ B x := (R.differentiableAt.comp x hp)
  have hf (w : V) : fderiv ℝ B x w = R (fderiv ℝ P x w) :=
    DFunLike.congr_fun ((R.hasFDerivAt.comp x hp.hasFDerivAt).fderiv) w
  have hvel (w : V) :
      fderiv ℝ Q x w = fderiv ℝ B x w + gaugeVelocity (Q x) (s w) (c w) := by
    rw [hf]
    exact gauge_derivative P Q r g hp hq hr' hg heq w
  have hv : flatForm ι κ ![fderiv ℝ Q x u,gaugeVelocity (Q x) (s v) (c v)] = 0 :=
    cut_vertical hw q hq (s v) (hs v) (c v) u
  have hu : flatForm ι κ ![fderiv ℝ B x v,gaugeVelocity (Q x) (s u) (c u)] = 0 := by
    rw [← ha]
    exact cut_vertical hw a hb (s u) (hs u) (c u) v
  change flatForm ι κ ![fderiv ℝ P x u,fderiv ℝ P x v] =
    flatForm ι κ ![fderiv ℝ Q x u,fderiv ℝ Q x v]
  symm
  rw [hvel v,cut_flat_add,hv,add_zero,cut_flat_swap,hvel u,cut_flat_add,hu,add_zero,
    cut_flat_swap,neg_neg,hf,hf]
  exact flatForm_gauge (r x) (g x) _ _

end Cutting.Degeneration.Transport

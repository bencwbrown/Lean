module

public import Cutting.Degeneration.PlotComparison
public import Cutting.Degeneration.ProjectionSquare
public import Cutting.Degeneration.QuotientForm

/-!
# Symplectic comparison on the regular locus

The three tests for smooth plots come from the compact quotient,
the semistable affine variety and homogeneous Proj ratios. The
two-form for each projection is computed by lifting through that
projection and restricting the ambient form. Equality holds on
plots whose residual balances may vary.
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
set_option maxHeartbeats 800000

namespace FibreComparison

variable (e : FibreComparison H D lam d E K t)

/-- Evaluation on the moment level with tag one. -/
def projEval (p : cutLocus L E d t) : AnalyticCut A D lam d t :=
  H.gitMap D lam d t ⟨cutArray 1 p,e.semistable p⟩

def gitEval (p : cutLocus L E d t) : H.GIT D lam d t :=
  Quotient.mk _ (⟨cutArray 1 p,e.semistable p⟩ : H.semistableSet D lam d t)

theorem projEval_eq (a b : cutLocus L E d t) (he : e.projEval a = e.projEval b) :
    cutMk K a = cutMk K b :=
  e.proj.injective ((e.proj_mk a).trans (he.trans (e.proj_mk b).symm))

theorem gitEval_eq (a b : cutLocus L E d t) (he : e.gitEval a = e.gitEval b) :
    cutMk K a = cutMk K b :=
  e.git.injective ((e.git_mk a).trans (he.trans (e.git_mk b).symm))

end FibreComparison

/-- The common pullback is smooth and closed. All three projections
are tested on every smooth lift to the level. -/
structure RegularComparisonAt (e : FibreComparison H D lam d E K t)
    (f : V → CutOrbit L E d t K) (x : V) : Prop where
  proj_smooth : SmoothCutAt (e.proj ∘ f) x ↔ CutLiftAt K f x
  git_smooth : H.gitLiftAt (e.git ∘ f) x ↔ CutLiftAt K f x
  through : SmoothCutAt (e.proj ∘ f) x → ∀ a, cutMk K a = f x →
    ∃ p : V → cutLocus L E d t, p x = a ∧ ContDiffAt ℝ ∞ (fun y => (p y).val) x ∧
      ∀ y, cutMk K (p y) = f y
  pullback : ∀ p : V → cutLocus L E d t, ContDiffAt ℝ ∞ (fun y => (p y).val) x →
    (∀ᶠ y in 𝓝 x, cutMk K (p y) = f y) →
    (quotientForm (cutMk K) f =ᶠ[𝓝 x] liftForm p) ∧
    (quotientForm e.gitEval (e.git ∘ f) =ᶠ[𝓝 x] liftForm p) ∧
    (quotientForm e.projEval (e.proj ∘ f) =ᶠ[𝓝 x] liftForm p)
  closed : SmoothCutAt (e.proj ∘ f) x →
    ContDiffAt ℝ ∞ (quotientForm e.projEval (e.proj ∘ f)) x ∧
    extDeriv (quotientForm e.projEval (e.proj ∘ f)) x = 0

theorem RegularComparisonAt.forms {e : FibreComparison H D lam d E K t}
    {f : V → CutOrbit L E d t K} (h : RegularComparisonAt e f x) (hs : CutLiftAt K f x) :
    quotientForm e.projEval (e.proj ∘ f) x = quotientForm (cutMk K) f x ∧
    quotientForm e.gitEval (e.git ∘ f) x = quotientForm (cutMk K) f x := by
  obtain ⟨p,hp,he⟩ := hs
  obtain ⟨h₁,h₂,h₃⟩ := h.pullback p hp he
  exact ⟨(h₃.trans h₁.symm).self_of_nhds,(h₂.trans h₁.symm).self_of_nhds⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ]
  {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {W : σ → ι → ℤ}

/-- Comparison for each real fibre of the same algebraic family.
The smooth structure on Proj is specified by its own coordinates. -/
theorem regular_comparison (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (e : FibreComparison H (latticeMap W) lam d (affineBalances U lam) (phaseMap W).ker t)
    (f : V → CutOrbit L (affineBalances U lam) d t (phaseMap W).ker)
    (hr : f x ∈ regularCut L (affineBalances U lam) d t (phaseMap W).ker) :
    RegularComparisonAt e f x := by
  classical
  let G := (phaseMap W).ker
  obtain ⟨P,hP,hid⟩ := exists_cutProjection_idempotent U lam W hw B hsplit
  have hs := smooth_proj_iff hP hid e hr
  have hreg (p : V → cutLocus L (affineBalances U lam) d t)
      (he : ∀ᶠ y in 𝓝 x, cutMk G (p y) = f y) :
      RegularLevel (balance (p x).val) d := by
    apply (cutMk_mem_regularCut G _).mp
    rw [he.self_of_nhds]
    exact hr
  have hproj (p : V → cutLocus L (affineBalances U lam) d t)
      (he : ∀ᶠ y in 𝓝 x, cutMk G (p y) = f y) :
      ∀ᶠ y in 𝓝 x, e.projEval (p y) = (e.proj ∘ f) y := by
    filter_upwards [he] with y hy
    rw [Function.comp_apply,← hy]
    exact (e.proj_mk _).symm
  refine ⟨hs,smooth_git_iff hP hid e hr,?_,?_,?_⟩
  · intro ha a hfa
    choose r hr' using fun y => cutMk_surjective G (f y)
    let p := fun y => if y = x then a else r y
    have hp (y) : cutMk G (p y) = f y := by
      unfold p
      split
      · subst y; exact hfa
      · exact hr' _
    have he : (fun y => e.proj (cutMk G (p y))) = e.proj ∘ f :=
      funext fun y => congrArg e.proj (hp y)
    obtain ⟨q,hq,hd,hq'⟩ := smooth_lift_through hP hid e p
      (hreg p (Eventually.of_forall hp)) (by rw [he]; exact ha)
    exact ⟨q,hq.trans (by simp [p]),hd,fun y => (hq' y).trans (hp y)⟩
  · intro p hd he
    have h := hreg p he
    refine ⟨quotientForm_germ hw (π := cutMk G) (fun _ _ h => h) h hd he,
      quotientForm_germ hw e.gitEval_eq h hd ?_,
      quotientForm_germ hw e.projEval_eq h hd (hproj p he)⟩
    filter_upwards [he] with y hy
    rw [Function.comp_apply,← hy]
    exact (e.git_mk _).symm
  intro ha
  obtain ⟨p,hd,he⟩ := hs.mp ha
  exact quotientForm_closed hw e.projEval_eq (hreg p he) hd (hproj p he)

end Cutting.Degeneration.Transport

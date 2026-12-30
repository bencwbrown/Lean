module

public import Cutting.Degeneration.ToricHamiltonian
public import Cutting.Degeneration.ProjectiveMoment
public import Cutting.Degeneration.PhaseAction
public import Cutting.Degeneration.PhaseGeometry
public import Cutting.Degeneration.ToricDirections

/-!
# Hamiltonians and commutation on every affine chart

Since chartLift is a section of dehom, its derivative gives a lift
of any affine tangent vector. Pairing this lift with a rotating vector
computes the Hamiltonian identity even when some coordinates vanish.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

private theorem chart_denominator (i : Option κ) (w : κ → ℂ) :
    (swapCoord i (chartLift i w)).1 ≠ 0 := by simp

private theorem chart_derivative (i : Option κ) (w u : κ → ℂ) :
    fderiv ℝ (dehom i) (chartLift i w) (fderiv ℝ (chartLift i) w u) = u := by
  have he : dehom i ∘ chartLift i = id := funext fun t => dehom_chartLift i t
  have hd := fderiv_comp w ((dehom_contDiffAt i (chart_denominator i w)).differentiableAt
    (by simp)) ((chartLift_contDiff i).differentiable (by simp) w)
  rw [he, fderiv_id] at hd
  exact DFunLike.congr_fun hd.symm u

/-- In period-one normalisation the contraction is minus the moment differential. -/
theorem spinChart_hamiltonian (r : ℝ) (i : Option κ) (w : κ → ℂ) (j : κ) (u : κ → ℂ) :
    r * fsChart i w ![spinChart i j w, u] =
      - fderiv ℝ (fun t => toricMoment r (chartPoint i t) j) w u := by
  have hω := fs_dehom i (chart_denominator i w) (spin j (chartLift i w))
    (fderiv ℝ (chartLift i) w u)
  rw [dehom_chartLift, chart_derivative] at hω
  have hm : (fun t => toricMoment r (chartPoint i t) j) = weight r j ∘ chartLift i :=
    funext fun t => toricMoment_mk r _ (chartLift_ne_zero i t) j
  rw [spinChart, hω, spin_hamiltonian r j (chartLift_ne_zero i w), hm,
    fderiv_comp w ((weight_smooth r j (chartLift_ne_zero i w)).differentiableAt (by simp))
      ((chartLift_contDiff i).differentiable (by simp) w), ContinuousLinearMap.comp_apply]

/-- Each Poisson bracket vanishes on the whole chart. -/
theorem spinChart_commutes (i : Option κ) (w : κ → ℂ) (j k : κ) :
    fsChart i w ![spinChart i j w, spinChart i k w] = 0 := by
  have hω := fs_dehom i (chart_denominator i w) (spin j (chartLift i w))
    (spin k (chartLift i w))
  rw [dehom_chartLift, spin_commutes j k (chartLift_ne_zero i w)] at hω
  exact hω

/-- Every moment is stationary in the direction of every generating circle. -/
theorem spinChart_first_integral (r : ℝ) (i : Option κ) (w : κ → ℂ) (j k : κ) :
    fderiv ℝ (fun t => toricMoment r (chartPoint i t) j) w (spinChart i k w) = 0 := by
  simpa only [spinChart_commutes, mul_zero, neg_eq_zero] using
    (spinChart_hamiltonian r i w j (spinChart i k w)).symm

end Cutting.Degeneration.Hopf

/-!
## Invariance of the fibre form under the whole torus

A fixed rotation is a unitary linear transformation before projectivising.
Dehomogenising its image gives the coordinate transition for the action,
including when the two affine charts are different.
-/

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

private def turnCLM (g : κ → Circle) : V κ →L[ℝ] V κ :=
  let P : V κ →L[ℂ] V κ := LinearMap.toContinuousLinearMap {
    toFun := turn g
    map_add' := fun a b => Prod.ext rfl (funext fun j =>
      mul_add (g j : ℂ) (a.2 j) (b.2 j))
    map_smul' := fun r a => turn_smul g r a }
  P.restrictScalars ℝ

theorem turn_herm (g : κ → Circle) (z u : V κ) :
    herm (turn g z) (turn g u) = herm z u := by
  unfold herm
  refine congrArg (star z.1 * u.1 + ·) (Finset.sum_congr rfl ?_)
  intro j _
  have hn : star (g j : ℂ) * (g j : ℂ) = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe,
      Complex.ofReal_one]
  rw [turn_apply, turn_apply, star_mul, mul_comm (star (z.2 j)), mul_mul_mul_comm,
    hn, one_mul]

theorem turn_fs (g : κ → Circle) {z : V κ} (hz : z ≠ 0) (u v : V κ) :
    fs (turn g z) (turn g u) (turn g v) = fs z u v := by
  rw [fs_formula (turn_ne_zero g hz), fs_formula hz, turn_herm, turn_herm,
    turn_herm, turn_sq]

/-- A torus element preserves the Fubini–Study form on every chart
where its input and its image are represented. -/
theorem toricRotate_symplectic (g : κ → Circle) (i k : Option κ) (w : κ → ℂ)
    (hk : toricRotate g (chartPoint i w) ∈ chartDomain k) (u v : κ → ℂ) :
    let F := fun t => chartCoord k (toricRotate g (chartPoint i t))
    fsChart k (F w) ![fderiv ℝ F w u, fderiv ℝ F w v] = fsChart i w ![u,v] := by
  intro F
  have he : F = dehom k ∘ (turnCLM g ∘ chartLift i) := by
    funext t
    exact (congrArg (chartCoord k) (toricRotate_mk g _ (chartLift_ne_zero i t))).trans
      (chartCoord_mk k _ (turn_ne_zero g (chartLift_ne_zero i t)))
  rw [chartPoint, toricRotate_mk] at hk
  have hi := chartLift_ne_zero i w
  have hd := (mk_mem_chartDomain k _ (turn_ne_zero g hi)).mp hk
  have hp := (turnCLM g).hasFDerivAt.comp w
    ((chartLift_contDiff i).differentiable (by simp) w).hasFDerivAt
  let hu := fderiv ℝ (chartLift i) w u
  let hv := fderiv ℝ (chartLift i) w v
  rw [he, fderiv_comp w ((dehom_contDiffAt k hd).differentiableAt (by simp))
    hp.differentiableAt, hp.fderiv]
  exact (fs_dehom k hd (turn g hu) (turn g hv)).trans
    ((turn_fs g hi hu hv).trans (fsChart_apply i w u v).symm)

end Cutting.Degeneration.Hopf

/-!
## Hamiltonian torus systems in a projective presentation

For a quotient with projective coordinates P, the reduced two-form in
chart i has expression r times fsChart i. The equations below refer to
the actual maps on the quotient. The fields appearing in the pairing
are the time derivatives of those maps, including at the boundary.
-/

open scoped ContDiff Manifold
open Filter Topology
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

variable {X : Type*} [TopologicalSpace X]
variable (P : X ≃ₜ Projectivization ℂ (V κ))

def momentDifferential (M : X → κ → ℝ) (i : Option κ) (w : κ → ℂ) (j : κ) :=
  fderiv ℝ (fun t => M (modelChart P i t) j) w

/-- The part of the quotient on which all homogeneous coordinates are nonzero. -/
def regularTorusSet := P ⁻¹' toricOpen κ

/-- A smooth action with its period-one generators in every affine chart. -/
structure HamiltonianTorus (r : ℝ) (A : (κ → Circle) → X → X) (M : X → κ → ℝ) : Prop where
  one : ∀ x, A 1 x = x
  mul : ∀ g h x, A (g*h) x = A g (A h x)
  continuous : Continuous (fun z : (κ → Circle) × X => A z.1 z.2)
  smooth :
    letI := transportAtlas (κ → ℂ) P
    ∀ g, ContMDiff 𝓘(ℝ,κ → ℂ) 𝓘(ℝ,κ → ℂ) ∞ (A g)
  smoothAlong :
    letI := transportAtlas (κ → ℂ) P
    ∀ {g : (κ → ℂ) → κ → Circle} {f : (κ → ℂ) → X} {w : κ → ℂ},
      ContDiffAt ℝ ∞ (fun t j => (g t j : ℂ)) w →
      ContMDiffAt 𝓘(ℝ,κ → ℂ) 𝓘(ℝ,κ → ℂ) ∞ f w →
      ContMDiffAt 𝓘(ℝ,κ → ℂ) 𝓘(ℝ,κ → ℂ) ∞ (fun t => A (g t) (f t)) w
  smoothMoment :
    letI := transportAtlas (κ → ℂ) P
    ContMDiff 𝓘(ℝ,κ → ℂ) 𝓘(ℝ,κ → ℝ) ∞ M
  periodic : ∀ j x, Function.Periodic (fun t => A (timeFactor j t) x) 1
  generator : ∀ i w j,
    HasDerivAt (fun t => chartCoord i (P (A (timeFactor j t) (modelChart P i w))))
      (spinChart i j w) 0
  contraction : ∀ i w j u,
    r * fsChart i w ![spinChart i j w,u] = -momentDifferential P M i w j u
  commute : ∀ (i : Option κ) w j k,
    r * fsChart i w ![spinChart i j w,spinChart i k w] = 0
  invariant : ∀ g x, M (A g x) = M x
  preserves : ∀ g i k w, P (A g (modelChart P i w)) ∈ chartDomain k → ∀ u v,
    let F := fun t => chartCoord k (P (A g (modelChart P i t)))
    r * fsChart k (F w) ![fderiv ℝ F w u,fderiv ℝ F w v] = r * fsChart i w ![u,v]

/-- The rank and freeness requirements use the same dense open set.
The range and orbit statements include the closed faces. -/
structure ToricSystem (r : ℝ) (A : (κ → Circle) → X → X) (M : X → κ → ℝ)
    : Prop extends HamiltonianTorus P r A M where
  positive : 0 < r
  image : Set.range M = momentSimplex κ r
  fibres : ∀ x y, M x = M y ↔ ∃ g, A g x = y
  effective : ∀ g, (∀ x, A g x = x) → g = 1
  isOpen : IsOpen (regularTorusSet P)
  dense : Dense (regularTorusSet P)
  interior : ∀ x, x ∈ regularTorusSet P ↔ (∀ j, 0 < M x j) ∧ ∑ j, M x j < r
  free : ∀ x ∈ regularTorusSet P, ∀ g, A g x = x → g = 1
  independent : ∀ x ∈ regularTorusSet P,
    LinearIndependent ℝ (momentDifferential P M none (chartCoord none (P x)))

theorem model_contraction (r : ℝ) (i : Option κ) (w : κ → ℂ) (j : κ) (u : κ → ℂ) :
    r * fsChart i w ![spinChart i j w,u] =
      -momentDifferential P (modelMoment P r) i w j u := by
  simp only [momentDifferential, modelMoment_chart]
  exact spinChart_hamiltonian r i w j u

theorem model_hamiltonian (r : ℝ) :
    HamiltonianTorus P r (modelAction P) (modelMoment P r) where
  one := modelAction_one P
  mul := modelAction_mul P
  continuous := modelAction_continuous P
  smooth := modelAction_smooth P
  smoothAlong := modelAction_smooth_lift P
  smoothMoment := modelMoment_smooth P r
  periodic j x t := congrArg (fun g => modelAction P g x) (timeFactor_periodic j t)
  generator := modelAction_deriv P
  contraction := model_contraction P r
  commute i w j k := by rw [spinChart_commutes, mul_zero]
  invariant g x := by rw [modelMoment, modelAction_apply, toricMoment_rotate]; rfl
  preserves g i k w hk u v := by
    rw [modelAction_chart] at hk
    simp only [modelAction_chart]
    exact congrArg (r * ·) (toricRotate_symplectic g i k w hk u v)

theorem model_toric {r : ℝ} (hr : 0 < r) : ToricSystem P r (modelAction P) (modelMoment P r) where
  toHamiltonianTorus := model_hamiltonian P r
  positive := hr
  image := modelMoment_range P hr
  fibres x y := by
    rw [modelMoment, modelMoment, toricMoment_eq_iff hr]
    exact exists_congr fun g => by rw [← modelAction_apply, P.injective.eq_iff]
  effective g h := by
    apply toricRotate_effective
    intro p
    obtain ⟨x,rfl⟩ := P.surjective p
    rw [← modelAction_apply, h]
  isOpen := (toricOpen_isOpen κ).preimage P.continuous
  dense := (toricOpen_dense κ).preimage P.isOpenMap
  interior x := toricOpen_iff_positive hr (P x)
  free x hx g hg := toricRotate_free (p := P x) hx (by rw [← modelAction_apply, hg])
  independent x hx := by
    have hf : P x ∈ toricOpen κ := hx
    have hi : P x ∈ chartDomain none := Set.mem_iInter.mp hf none
    have hw : chartPoint none (chartCoord none (P x)) ∈ toricOpen κ := by
      rw [show chartPoint none (chartCoord none (P x)) = P x from (affineChart none).left_inv hi]
      exact hf
    exact toric_differentials_independent hr hw (model_contraction P r none _)

end Cutting.Degeneration.Hopf

module

public import Cutting.Degeneration.PhaseAnchor
public import Cutting.Degeneration.CutActions

/-!
# A smooth local representative of each compact orbit

Project the independently read pair phases to the compact kernel by
dividing out the chosen section of the residual phase map. Rotating
by the inverse of this projection and the inverse cutting phase
preserves each orbit. It identifies representatives of the same orbit
throughout the open set of the chosen coordinates.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology Set
namespace Cutting.Degeneration.Transport

variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {E : Set (ι → ℝ)} {d t : ℝ}

namespace ChartPhase

def correction (W B : σ → ι → ℤ) (u : ι → Circle) :=
  phaseSection B (phaseMap W u) / u

theorem correction_mem [DecidableEq σ] (W B : σ → ι → ℤ)
    (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0) (u : ι → Circle) :
    correction W B u ∈ (phaseMap W).ker := by
  change phaseMap W (correction W B u) = 1
  rw [correction,map_div,phaseMap_section W B hsplit,div_self']

theorem correction_mul (W B : σ → ι → ℤ) (u r : ι → Circle) (hr : r ∈ (phaseMap W).ker) :
    correction W B (r * u) * r = correction W B u := by
  have h : phaseMap W r = 1 := hr
  rw [correction,correction,map_mul,h,one_mul,mul_comm r u,← div_div,div_mul_cancel]

theorem correction_smooth (W B : σ → ι → ℤ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V} {u : V → ι → Circle}
    (hu : ∀ i, ContDiffAt ℝ ∞ (fun y => (u y i : ℂ)) x) (i : ι) :
    ContDiffAt ℝ ∞ (fun y => (correction W B (u y) i : ℂ)) x :=
  div_smooth (f := fun y => phaseSection B (phaseMap W (u y)) i) (g := fun y => u y i)
    (map_smooth (fun i j => B j i) (f := fun y => phaseMap W (u y))
      (map_smooth W (f := u) hu) i) (hu i)

theorem turn_smooth {u : Ambient ι κ → ι → Circle} {c : Ambient ι κ → Circle}
    {x : Ambient ι κ}
    (hc : ContDiffAt ℝ ∞ (fun y => (c y : ℂ)) x)
    (hu : ∀ i, ContDiffAt ℝ ∞ (fun y => (u y i : ℂ)) x) :
    ContDiffAt ℝ ∞ (fun y => turn (u y) (c y) y) x := by
  have h : ContDiffAt ℝ ∞ (fun y : Ambient ι κ => y) x := contDiffAt_id
  change ContDiffAt ℝ ∞ (fun y : Ambient ι κ =>
    (y.1, fun i => (u y i : ℂ) * y.2.1 i, fun i => (c y : ℂ) / u y i * y.2.2.1 i,
      (c y : ℂ) • y.2.2.2.1, (c y : ℂ) * y.2.2.2.2)) x
  refine h.fst.prodMk (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_
    ((hc.smul h.snd.snd.snd.fst).prodMk (hc.mul h.snd.snd.snd.snd))))
  · exact contDiffAt_pi.mpr fun i => (hu i).mul (contDiffAt_pi.mp h.snd.fst i)
  exact contDiffAt_pi.mpr fun i =>
    (div_smooth (f := c) (g := fun y => u y i) hc (hu i)).mul
      (contDiffAt_pi.mp h.snd.snd.fst i)

end ChartPhase

open ChartPhase

/-- Smooth local orbit normalisation with a prescribed fixed point. -/
theorem local_phase_normal [DecidableEq σ] (W : σ → ι → ℤ) (B : σ → ι → ℤ)
    (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (a : cutLocus L E d t) (hr : RegularLevel (balance a.val) d) :
    ∃ (O : Set (Ambient ι κ)) (N : Ambient ι κ → Ambient ι κ),
      IsOpen O ∧ a.val ∈ O ∧ ContDiffOn ℝ ∞ N O ∧ N a.val = a.val ∧
      (∀ p : cutLocus L E d t, p.val ∈ O → ∃ q : cutLocus L E d t, q.val = N p.val ∧
        cutMk (phaseMap W).ker q = cutMk (phaseMap W).ker p) ∧
      ∀ p q : cutLocus L E d t, p.val ∈ O → q.val ∈ O →
        cutMk (phaseMap W).ker p = cutMk (phaseMap W).ker q → N p.val = N q.val := by
  obtain ⟨O,u,c,hO,ha,hu,hc,hs,hm⟩ := read_phases a hr
  let N := fun y => turn (correction W B (u y)) (c y)⁻¹ y
  refine ⟨O,N,hO,ha,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨h₁,h₂⟩ := hs y hy
    exact (turn_smooth (u := fun z => correction W B (u z)) (c := fun z => (c z)⁻¹)
      (h₁.inv (Circle.coe_ne_zero _)) (correction_smooth W B (u := u) h₂)).contDiffWithinAt
  · simp only [N,hu,hc,correction,map_one,div_one,inv_one]
    exact jointRotate_one _
  · intro p _
    let θ := (correction W B (u p.val),(c p.val)⁻¹,(c p.val)⁻¹)
    exact ⟨phaseCut θ p,rfl,((cutMk_eq (phaseMap W).ker p (phaseCut θ p)).mpr
      ⟨correction W B (u p.val),correction_mem W B hsplit _,(c p.val)⁻¹,rfl⟩).symm⟩
  intro p q hp _ he
  obtain ⟨r,hr',g,hq⟩ := (cutMk_eq _ _ _).mp he
  have hq' : turn r g p.val = q.val := hq
  obtain ⟨h₁,h₂⟩ := hm p.val hp r g
  have hm' : (correction W B (r * u p.val),(g * c p.val)⁻¹,(g * c p.val)⁻¹) *
      ((r,g,g) : CutPhases ι) = (correction W B (u p.val),(c p.val)⁻¹,(c p.val)⁻¹) := by
    refine Prod.ext (correction_mul W B _ r hr') (Prod.ext ?_ ?_)
    all_goals
      change (g * c p.val)⁻¹ * g = (c p.val)⁻¹
      rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  unfold N
  rw [← hq',h₁,h₂]
  exact congrArg Subtype.val ((congrArg (fun θ => phaseCut θ p) hm'.symm).trans
    (phaseCut_mul (correction W B (r * u p.val),(g * c p.val)⁻¹,(g * c p.val)⁻¹) (r,g,g) p))

end Cutting.Degeneration.Transport

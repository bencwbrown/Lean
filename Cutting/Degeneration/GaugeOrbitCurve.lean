module

public import Cutting.Degeneration.CutRadical
public import Cutting.Degeneration.CutActions
public import Cutting.Degeneration.ResidualPhases
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Gauge directions on the compact level

Every infinitesimal gauge direction is the velocity of an actual
curve in a single compact orbit. Thus any local normalisation
constant on orbits kills that direction.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ σ : Type} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d t : ℝ}
  {K : Subgroup (ι → Circle)} {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ}
  {W : σ → ι → ℤ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

private theorem phase_speed (r : ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => (Circle.exp (r * t) : ℂ) * z)
      (Complex.I * (r : ℂ) * z) 0 := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
    (r : ℂ)).mul_const Complex.I).cexp.mul_const z
  simpa [Circle.coe_exp, Complex.ofRealCLM_apply, mul_comm, mul_left_comm, mul_assoc] using h

private theorem rotated_speed (p : Ambient ι κ) (r : ι → ℝ) (c : ℝ) :
    HasDerivAt (fun s : ℝ => rotateAmbient κ (fun i => Circle.exp (r i * s))
      (Circle.exp (c * s)) (Circle.exp (c * s)) p) (gaugeVelocity p r c) 0 := by
  have hz := hasDerivAt_pi.mpr (fun i => phase_speed (r i) (p.2.1 i))
  have hw := hasDerivAt_pi.mpr (fun i => phase_speed (c - r i) (p.2.2.1 i))
  have hU := hasDerivAt_pi.mpr (fun j => phase_speed c (p.2.2.2.1 j))
  have he := (hasDerivAt_const (0 : ℝ) p.1).prodMk
    (hz.prodMk (hw.prodMk (hU.prodMk (phase_speed c p.2.2.2.2))))
  simp only [sub_mul,Circle.exp_sub,Circle.coe_div,Complex.ofReal_sub,mul_sub] at he
  simp only [gaugeVelocity,weightVelocity,sub_mul]
  exact he

private theorem exp_ker (W : σ → ι → ℤ) (r : ι → ℝ)
    (h : ∀ j, ∑ i, (W j i : ℝ) * r i = 0) (s : ℝ) :
    (fun i => Circle.exp (r i * s)) ∈ (phaseMap W).ker := by
  apply MonoidHom.mem_ker.mpr
  funext j
  rw [phaseMap_apply]
  have hs : (∑ i, W j i • (r i * s)) = 0 := by
    simp only [zsmul_eq_mul,← mul_assoc,← Finset.sum_mul,h,zero_mul]
  have he (T : Finset ι) :
      (∏ i ∈ T, Circle.exp (r i * s) ^ W j i) =
        Circle.exp (∑ i ∈ T, W j i • (r i * s)) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,Circle.exp_add,Circle.exp_zsmul]
  rw [he,hs,Circle.exp_zero]
  rfl

theorem gauge_curve (a : cutLocus L A d t) {v : Ambient ι κ}
    (hv : v ∈ gaugePlane W a.val) :
    ∃ p : ℝ → cutLocus L A d t, p 0 = a ∧ HasDerivAt (fun s => (p s).val) v 0 ∧
      ∀ s, cutMk (phaseMap W).ker (p s) = cutMk (phaseMap W).ker a := by
  obtain ⟨r,c,hr,rfl⟩ := hv
  let θ (s : ℝ) : CutPhases ι :=
    (fun i => Circle.exp (r i * s),Circle.exp (c * s),Circle.exp (c * s))
  have h : θ 0 = 1 := by simp [θ]; rfl
  exact ⟨fun s => phaseCut (θ s) a,by simp only [h,phaseCut_one],rotated_speed a.val r c,
    fun s => ((cutMk_eq _ _ _).mpr ⟨_,exp_ker W r hr s,Circle.exp (c * s),rfl⟩).symm⟩

end Cutting.Degeneration.Transport

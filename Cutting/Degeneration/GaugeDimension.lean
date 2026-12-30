module

public import Cutting.Degeneration.CutRadical
public import Cutting.Degeneration.JointSubmersion
import Mathlib.Tactic.Ring

/-!
# Dimension of the compact orbit

The moment derivatives in the joint equations can all be prescribed.
Pairing with the infinitesimal action therefore detects every angular
velocity. The only linear condition on the pair velocities is Wr = 0.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ κ : Type} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {W : σ → ι → ℤ} {p : Ambient ι κ} {ℓ : ι → ℝ} {t d : ℝ}

theorem gaugeVelocity_eq_zero (hL : Function.Injective L) (hp : p ∈ levelAt L ℓ d t)
    (hr : RegularLevel ℓ d) (r : ι → ℝ) (c : ℝ) (hv : gaugeVelocity p r c = 0) :
    r = 0 ∧ c = 0 := by
  obtain ⟨R,hR⟩ := decoder_exists hL
  obtain ⟨he,ht,_⟩ := (graphJoint_iff _).mp (attach_joint hR hp.1)
  have hs := joint_surjective (x := attach R p) hr hp.1 he ht
  have h (b : ι → ℝ) (e : ℝ) : (∑ i, r i * b i) + c * e = 0 := by
    obtain ⟨V,hV⟩ := hs ((0,0,b,e),0)
    rw [systemMap_fderiv] at hV
    have hb : fderiv ℝ balance p V.1 = b := by
      funext i
      rw [balance_fderiv]
      exact congrArg (fun z : Equations ι κ × ℂ => z.1.2.2.1 i) hV
    have hd : fderiv ℝ amount p V.1 = e := by
      rw [amount_fderiv]
      exact congrArg (fun z : Equations ι κ × ℂ => z.1.2.2.2) hV
    have hφ := flatForm_rotation p V.1 r c 0
    simp only [add_zero,zero_mul,hb,hd] at hφ
    have hz : flatForm ι κ ![V.1,gaugeVelocity p r c] = 0 := by
      rw [hv,flatForm_apply]
      simp [planeDet]
    exact (div_eq_zero_iff.mp (hφ.symm.trans hz)).resolve_right
      (mul_pos zero_lt_two Real.pi_pos).ne'
  refine ⟨?_,by simpa using h 0 1⟩
  classical
  funext i
  simpa using h (fun j => if j = i then 1 else 0) 0

def angularMap (W : σ → ι → ℤ) : (ι → ℝ) →ₗ[ℝ] (σ → ℝ) where
  toFun r j := ∑ i, (W j i : ℝ) * r i
  map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a r
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (W j _ : ℝ) a]
    rw [Finset.mul_sum]

def orbitVelocity (W : σ → ι → ℤ) (p : Ambient ι κ) :
    (angularMap W).ker × ℝ →ₗ[ℝ] Ambient ι κ where
  toFun u := gaugeVelocity p u.1.val u.2
  map_add' := by
    rintro ⟨r,c⟩ ⟨s,b⟩
    refine Prod.ext (by simp [gaugeVelocity, weightVelocity]) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) ?_)))
    all_goals
      simp [gaugeVelocity, weightVelocity]
      ring
  map_smul' := by
    rintro a ⟨r,c⟩
    refine Prod.ext (by simp [gaugeVelocity, weightVelocity]) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) ?_)))
    all_goals
      simp [gaugeVelocity, weightVelocity, Complex.real_smul]
      ring

theorem orbitVelocity_injective (W : σ → ι → ℤ) (hL : Function.Injective L)
    (hp : p ∈ levelAt L ℓ d t) (hr : RegularLevel ℓ d) :
    Function.Injective (orbitVelocity W p) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨r,c⟩ h
  obtain ⟨hr',hc⟩ := gaugeVelocity_eq_zero hL hp hr r.val c h
  exact Prod.ext (Subtype.ext hr') hc

omit [Fintype κ] in
theorem orbitVelocity_range (W : σ → ι → ℤ) (p : Ambient ι κ) :
    LinearMap.range (orbitVelocity W p) = gaugePlane W p := by
  ext v
  constructor
  · rintro ⟨⟨r,c⟩,rfl⟩
    exact ⟨r.val,c,fun j => congrFun r.property j,rfl⟩
  rintro ⟨r,c,hr,rfl⟩
  exact ⟨(⟨r,funext hr⟩,c),rfl⟩

theorem gaugePlane_dimension [Fintype σ] (hs : Function.Surjective (angularMap W))
    (hL : Function.Injective L) (hp : p ∈ levelAt L ℓ d t) (hr : RegularLevel ℓ d) :
    Module.finrank ℝ (gaugePlane W p) + Fintype.card σ = Fintype.card ι + 1 := by
  have hn := (angularMap W).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_pi,Module.finrank_pi] at hn
  rw [← orbitVelocity_range,LinearMap.finrank_range_of_inj (orbitVelocity_injective W hL hp hr),
    Module.finrank_prod,Module.finrank_self]
  omega

end Cutting.Degeneration.Transport

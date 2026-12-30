module

public import Cutting.Degeneration.PartIIRegularity
public import Cutting.Degeneration.ProjectivePlane
public import Cutting.Degeneration.PlaneFamily
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing the hypotheses on the cut of T*ℙ²

The diagonal circle sees the sum of the three moments. On the
hyperkähler level the real sum is one, so at least one pair is
nonzero. On a positive rotation level we can scale both vectors
to change the rotation moment while keeping all three sums fixed.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.ProjectivePlane

open Cutting.Hypertoric Transport

def planeWeights : Fin 2 → Fin 3 → ℤ := ![![1,0,-1],![0,1,-1]]

private theorem plane_apply (x : Fin 2 → ℝ) :
    normalMap planeWeights x = ![x 0,x 1,-(x 0 + x 1)] := by
  funext i
  fin_cases i <;> simp [normalMap_apply,planeWeights,Fin.sum_univ_two]
  ring

theorem planeData : PartIIData planeWeights (lift 1) where
  primitive := by
    intro i
    fin_cases i
    · exact ⟨LinearMap.proj 0,rfl⟩
    · exact ⟨LinearMap.proj 1,rfl⟩
    · exact ⟨-LinearMap.proj 0,rfl⟩
  span := by
    apply top_unique
    apply (Submodule.top_le_span_range_iff_forall_exists_fun ℤ).mpr
    intro u
    refine ⟨![u 0,u 1,0],?_⟩
    funext i
    fin_cases i <;> simp [Finset.sum_apply,Fin.sum_univ_three,planeWeights]
  bounded := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1,fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_⟩
    have h₀ := hx 0
    have h₁ := hx 1
    have h₂ := hx 2
    simp [plane_apply,lift] at h₀ h₁ h₂
    rw [Real.norm_eq_abs,abs_le]
    fin_cases i <;> constructor <;> norm_num <;> linarith
  nonempty := ⟨0,by intro i; fin_cases i <;> simp [lift]⟩

local notation "U" => normalMap planeWeights

private theorem plane_range (y : Fin 3 → ℝ) :
    y ∈ (U).range ↔ ∑ i, y i = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    simp [plane_apply,Fin.sum_univ_three]
  · intro h
    rw [Fin.sum_univ_three] at h
    refine ⟨![y 0,y 1],?_⟩
    rw [plane_apply]
    funext i
    fin_cases i <;> simp
    linarith

private theorem plane_sum {p : (Fin 3 → ℂ) × (Fin 3 → ℂ)}
    (hp : hyperMoment U p = ((U).range.mkQ (fun i => (lift 1 i : ℝ)),0,0)) :
    (∑ i, coordMoment (p.1 i)) - (∑ i, coordMoment (p.2 i)) = 1 := by
  have h := (plane_range _).mp ((Submodule.Quotient.eq (U).range).mp (congrArg Prod.fst hp))
  simp only [Pi.sub_apply,Finset.sum_sub_distrib] at h
  norm_num [lift,Fin.sum_univ_three] at h ⊢
  linarith

theorem plane_parameter_regular : HyperDualRegular U (lift 1) := by
  apply hyperDualRegular_iff.mpr
  intro p hp
  have hn : ∃ i, ¬ (p.1 i = 0 ∧ p.2 i = 0) := by
    by_contra! h
    have hs := plane_sum hp
    simp [fun i => (h i).1,fun i => (h i).2,coordMoment_zero] at hs
  obtain ⟨j,hj⟩ := hn
  apply (hyperMoment_rank_iff U p).mpr
  intro y
  have hm : (y - Pi.single j (∑ i, y i)) ∈ (U).range := by
    rw [plane_range]
    simp [Finset.sum_sub_distrib,Pi.single_apply]
  obtain ⟨b,hb⟩ := hm
  refine ⟨b,fun i hz hw => ?_⟩
  have hi : i ≠ j := by rintro rfl; exact hj ⟨hz,hw⟩
  simp [hb,hi]

private theorem dot_sum (z : Fin 3 → ℂ) (a : ℝ) :
    (∑ i, dot (z i) (a • z i)) = a * (2 * ∑ i, coordMoment (z i)) := by
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← coordMoment_dot,map_smul,smul_eq_mul,coordMoment_dot,dot_self,coordMoment]
  ring

/-- Every positive real level is regular for fibre rotation in this example. -/
theorem plane_rotation_regular {d : ℝ} (hd : 0 < d) :
    RotationQuotientRegular U (lift 1) d := by
  apply rotationQuotientRegular_iff.mpr
  intro p hp hΦ r
  let a := r / (2 * (1 + d))
  let b := r / (2 * d)
  let v : (Fin 3 → ℂ) × (Fin 3 → ℂ) := (fun i => a • p.1 i,fun i => b • p.2 i)
  have hw : ∑ i, coordMoment (p.2 i) = d := hΦ
  have hz : ∑ i, coordMoment (p.1 i) = 1 + d := by linarith [plane_sum hp]
  have hw' : ∑ i, dot (p.2 i) (v.2 i) = r := by
    change ∑ i, dot (p.2 i) (b • p.2 i) = r
    rw [dot_sum,hw]
    exact div_mul_cancel₀ r (by positivity)
  have hz' : ∑ i, dot (p.1 i) (v.1 i) = r := by
    change ∑ i, dot (p.1 i) (a • p.1 i) = r
    rw [dot_sum,hz]
    exact div_mul_cancel₀ r (by positivity)
  have he (i : Fin 3) : p.2 i * v.1 i + p.1 i * v.2 i =
      (a+b) • (p.1 i * p.2 i) := by
    simp [v,Complex.real_smul]
    ring
  refine ⟨v,?_,by rw [fibreRotationMoment_fderiv,hw']⟩
  rw [hyperMoment,Prod.mk.injEq,Prod.mk.injEq] at hp
  rw [hyperMoment_fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [Prod.fst_zero,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,plane_range,
      Finset.sum_sub_distrib,hz',hw',sub_self]
  · simp only [he,Complex.smul_re,Prod.snd_zero,Prod.fst_zero]
    exact (map_smul (U).range.mkQ (a+b) (fun i => (p.1 i * p.2 i).re)).trans
      (by rw [hp.2.1,smul_zero])
  · simp only [he,Complex.smul_im,Prod.snd_zero]
    exact (map_smul (U).range.mkQ (a+b) (fun i => (p.1 i * p.2 i).im)).trans
      (by rw [hp.2.2,smul_zero])

/-- In the cut at one the barycentre and the specified outer point
are regular. A point on an interior wall and a boundary point away
from all walls exhibit the two distinct obstructions. -/
theorem plane_residual_tests :
    ResidualQuotientRegular planeData.injective (lift 1) 1 ![1/3,1/3] ∧
    ResidualQuotientRegular planeData.injective (lift 1) 1 ![-1/3,1/3] ∧
    ¬ ResidualQuotientRegular planeData.injective (lift 1) 1 ![0,1/3] ∧
    ¬ ResidualQuotientRegular planeData.injective (lift 1) 1 ![-1,1/3] := by
  simp only [planeData.residual_iff zero_lt_one,plane_apply]
  refine ⟨?_,?_,?_,?_⟩
  · convert barycentre_regular using 1
    funext i
    fin_cases i <;> norm_num [lift,barycentreLevel]
  · convert outer_regular using 1
    funext i
    fin_cases i <;> norm_num [lift,outerLevel]
  · intro h
    exact h.2 0 (by norm_num [lift])
  · intro h
    have hs := h.1
    norm_num [lift,realSlack,Fin.sum_univ_three] at hs

/-- Both failed tests occur inside the moment image, including the
point with no zero entry and slack exactly one. -/
theorem plane_critical_attained :
    let μ := residualMoment (L := transportAxis) (d := 1) (t := 1)
      (lift 1) planeData.injective (phaseMap planeWeights).ker
    ![0,1/3] ∈ Set.range μ ∧ ![-1,1/3] ∈ Set.range μ := by
  simp only [residualMoment_image,Set.mem_ofPred_eq,plane_apply]
  norm_num [lift,realSlack,Fin.sum_univ_three]

end Cutting.Degeneration.ProjectivePlane

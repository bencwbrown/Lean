module

public import Cutting.Degeneration.StageSpace
import Mathlib.Topology.LocalAtTarget

/-!
# The iterated cut and its projection

The product projection from the first quotient restricts to the
preimage of the circle level. Openness of that restriction holds
even when the level is a closed subset of positive codimension.
Then divide by the diagonal circle.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Set Topology TopologicalSpace

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- View the combined level as a preimage under the product projection. -/
def firstStageDomain (lam : ι → ℤ) (d : ℝ) : originalLevel W lam d ≃ₜ
    (Prod.map (hyperMk W (lam := lam)) (id : ℂ → ℂ) ⁻¹' rotatedLevel W lam d) where
  toFun p := ⟨(⟨p.val.1,((originalLevel_iff W lam d p.val).mp p.property).1⟩,p.val.2),
    ((originalLevel_iff W lam d p.val).mp p.property).2⟩
  invFun z := ⟨(z.val.1.val,z.val.2),
    (originalLevel_iff W lam d _).mpr ⟨z.val.1.property,z.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply Continuous.prodMk
    · apply continuous_induced_rng.mpr
      exact continuous_subtypeVal.fst
    · exact continuous_subtypeVal.snd
  continuous_invFun := continuous_induced_rng.mpr
    ((continuous_subtypeVal.comp continuous_subtypeVal.fst).prodMk continuous_subtypeVal.snd)

/-- Restricted projection on the hyperkähler quotient times the line. -/
def firstStage (p : originalLevel W lam d) : rotatedLevel W lam d :=
  (rotatedLevel W lam d).restrictPreimage (Prod.map (hyperMk W) id) (firstStageDomain W lam d p)

theorem firstStage_isOpenQuotientMap :
    IsOpenQuotientMap (firstStage W (lam := lam) (d := d)) :=
  (((hyperMk_isOpenQuotientMap W).prodMap IsOpenQuotientMap.id).restrictPreimage
    (rotatedLevel W lam d)).comp (firstStageDomain W lam d).isOpenQuotientMap

/-- The original pair at each representative. -/
def firstPair (p : originalLevel W lam d) : hyperLevel W lam :=
  ⟨p.val.1,((originalLevel_iff W lam d _).mp p.property).1⟩

theorem firstStage_val (p : originalLevel W lam d) :
    (firstStage W p).val = (hyperMk W (firstPair W p),p.val.2) := rfl

/-- Equality at a fixed cutting phase retains exactly the freedom to
change the K representative from the first stage. -/
theorem levelRotate_firstStage_iff (γ : Circle) (p q : originalLevel W lam d) :
    levelRotate W γ (firstStage W p) = firstStage W q ↔
      ∃ k : (phaseMap W).ker, stageAct W (k,γ) p.val = q.val := by
  rw [Subtype.ext_iff]
  change (hyperMk W (hyperTurn W (1,γ) (firstPair W p)), (γ : ℂ) * p.val.2) =
    (hyperMk W (firstPair W q),q.val.2) ↔ _
  rw [Prod.mk.injEq,hyperMk_eq]
  have he (k : (phaseMap W).ker) :
      hyperTurn W (k,1) (hyperTurn W (1,γ) (firstPair W p)) =
        hyperTurn W (k,γ) (firstPair W p) := by
    rw [← hyperTurn_mul]
    simp
  constructor
  · rintro ⟨⟨k,hk⟩,hy⟩
    rw [he] at hk
    exact ⟨k,Prod.ext (congrArg Subtype.val hk) hy⟩
  · rintro ⟨k,hk⟩
    have hb := congrArg Prod.fst hk
    exact ⟨⟨k,(he k).trans (Subtype.ext hb)⟩,congrArg Prod.snd hk⟩

theorem firstStage_eq (p q : originalLevel W lam d) :
    firstStage W p = firstStage W q ↔
      ∃ k : (phaseMap W).ker, stageAct W (k,1) p.val = q.val := by
  rw [← levelRotate_firstStage_iff,levelRotate_one]

def rotationSetoid (lam : ι → ℤ) (d : ℝ) : Setoid (rotatedLevel W lam d) :=
  stageOrbitSetoid (levelRotate W) (levelRotate_one W) (levelRotate_mul W)

/-- The cut formed after taking the hyperkähler quotient. -/
abbrev StagedCut (lam : ι → ℤ) (d : ℝ) := Quotient (rotationSetoid W lam d)

def secondStage (p : rotatedLevel W lam d) : StagedCut W lam d := Quotient.mk _ p

theorem secondStage_eq (p q : rotatedLevel W lam d) :
    secondStage W p = secondStage W q ↔ ∃ γ, levelRotate W γ p = q :=
  Quotient.eq

theorem secondStage_isOpenQuotientMap :
    IsOpenQuotientMap (secondStage W (lam := lam) (d := d)) :=
  stageOrbit_open (levelRotate W) _ isQuotientMap_quotient_mk' (secondStage_eq W)
    (fun _ => (levelRotate_continuous W).comp (continuous_const.prodMk continuous_id))

def stageMk (p : originalLevel W lam d) : StagedCut W lam d :=
  secondStage W (firstStage W p)

theorem stageMk_isOpenQuotientMap :
    IsOpenQuotientMap (stageMk W (lam := lam) (d := d)) :=
  (secondStage_isOpenQuotientMap W).comp (firstStage_isOpenQuotientMap W)

theorem stageMk_eq (p q : originalLevel W lam d) :
    stageMk W p = stageMk W q ↔ ∃ g : stageGroup W, stageAct W g p.val = q.val := by
  simp only [stageMk,secondStage_eq,levelRotate_firstStage_iff]
  constructor
  · rintro ⟨γ,k,h⟩
    exact ⟨(k,γ),h⟩
  · rintro ⟨⟨k,γ⟩,h⟩
    exact ⟨γ,k,h⟩

theorem stagedCut_topology (lam : ι → ℤ) (d : ℝ) :
    T2Space (StagedCut W lam d) ∧ SecondCountableTopology (StagedCut W lam d) := by
  have := (hyperOrbit_topology W lam).1
  exact ⟨stageOrbit_t2 (levelRotate W) _ (secondStage_isOpenQuotientMap W)
    (secondStage_eq W) (levelRotate_continuous W),
    (stageMk_isOpenQuotientMap W).secondCountableTopology⟩

end Cutting.Degeneration.Transport

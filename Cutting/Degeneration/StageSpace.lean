module

public import Cutting.Degeneration.StageAction
public import Cutting.Degeneration.StageOrbits

/-!
# First stage of the compact quotient

Divide the full hyperkähler level by K before imposing any cutting
condition. Fibre rotation commutes with K, so both the action and its
moment descend. The product with the cutting line uses the diagonal
circle action.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Set Topology TopologicalSpace

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def hyperTurn (g : stageGroup W) (x : hyperLevel W lam) : hyperLevel W lam :=
  ⟨(stageAct W g (x.val,0)).1,hyperAct_mem W g x.property⟩

theorem hyperTurn_one (x : hyperLevel W lam) : hyperTurn W 1 x = x :=
  Subtype.ext (congrArg Prod.fst (stageAct_one W (x.val,0)))

theorem hyperTurn_mul (g h : stageGroup W) (x : hyperLevel W lam) :
    hyperTurn W (g*h) x = hyperTurn W g (hyperTurn W h x) := by
  apply Subtype.ext
  change (stageAct W (g*h) (x.val,0)).1 = _
  rw [stageAct_mul]
  rfl

theorem hyperTurn_continuous :
    Continuous (fun z : stageGroup W × hyperLevel W lam => hyperTurn W z.1 z.2) :=
  continuous_induced_rng.mpr ((stageAct_continuous W).comp
    (continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_const))).fst

theorem hyperTurn_moment (g : stageGroup W) (x : hyperLevel W lam) :
    fibreRotationMoment (hyperTurn W g x).val = fibreRotationMoment x.val :=
  stageAct_rotation W g (x.val,0)

def hyperSetoid (lam : ι → ℤ) : Setoid (hyperLevel W lam) :=
  stageOrbitSetoid (fun k : (phaseMap W).ker => hyperTurn W (k,1))
    (hyperTurn_one W) (by
      intro k l x
      simpa only [Prod.mk_mul_mk,one_mul] using hyperTurn_mul W (k,1) (l,1) x)

/-- The uncut hypertoric quotient. -/
abbrev HyperOrbit (lam : ι → ℤ) := Quotient (hyperSetoid W lam)

def hyperMk (x : hyperLevel W lam) : HyperOrbit W lam := Quotient.mk _ x

theorem hyperMk_eq (x y : hyperLevel W lam) :
    hyperMk W x = hyperMk W y ↔ ∃ k : (phaseMap W).ker, hyperTurn W (k,1) x = y :=
  Quotient.eq

theorem hyperMk_isOpenQuotientMap : IsOpenQuotientMap (hyperMk W (lam := lam)) :=
  stageOrbit_open (fun k : (phaseMap W).ker => hyperTurn W (k,1)) _
    isQuotientMap_quotient_mk' (hyperMk_eq W)
    (fun _ => (hyperTurn_continuous W).comp (continuous_const.prodMk continuous_id))

theorem hyperOrbit_topology (lam : ι → ℤ) :
    T2Space (HyperOrbit W lam) ∧ SecondCountableTopology (HyperOrbit W lam) := by
  let _ : CompactSpace (phaseMap W).ker :=
    isCompact_iff_compactSpace.mp (phaseMap_ker_closed W).isCompact
  refine ⟨stageOrbit_t2 (fun k : (phaseMap W).ker => hyperTurn W (k,1)) _
    (hyperMk_isOpenQuotientMap W) (hyperMk_eq W) ?_,
    (hyperMk_isOpenQuotientMap W).secondCountableTopology⟩
  exact (hyperTurn_continuous W).comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

/-- The rotation moment on the uncut quotient. -/
def rotationMoment : HyperOrbit W lam → ℝ :=
  Quotient.lift (fun x => fibreRotationMoment x.val) (by
    rintro x _ ⟨k,rfl⟩
    exact (hyperTurn_moment W (k,1) x).symm)

theorem rotationMoment_mk (x : hyperLevel W lam) :
    rotationMoment W (hyperMk W x) = fibreRotationMoment x.val := rfl

theorem rotationMoment_continuous : Continuous (rotationMoment W (lam := lam)) :=
  (hyperMk_isOpenQuotientMap W).isQuotientMap.continuous_iff.mpr
    (fibreRotationMoment_smooth.continuous.comp continuous_subtypeVal)

/-- Rotation of the cotangent coordinates on the first quotient. -/
def hyperRotate (γ : Circle) : HyperOrbit W lam → HyperOrbit W lam :=
  Quotient.lift (fun x => hyperMk W (hyperTurn W (1,γ) x)) (by
    rintro x _ ⟨k,rfl⟩
    refine (hyperMk_eq W _ _).mpr ⟨k,?_⟩
    rw [← hyperTurn_mul,← hyperTurn_mul,mul_comm])

theorem hyperRotate_mk (γ : Circle) (x : hyperLevel W lam) :
    hyperRotate W γ (hyperMk W x) = hyperMk W (hyperTurn W (1,γ) x) := rfl

theorem hyperRotate_one (x : HyperOrbit W lam) : hyperRotate W 1 x = x := by
  obtain ⟨p,rfl⟩ := (hyperMk_isOpenQuotientMap W).surjective x
  exact congrArg (hyperMk W) (hyperTurn_one W p)

theorem hyperRotate_mul (γ δ : Circle) (x : HyperOrbit W lam) :
    hyperRotate W (γ*δ) x = hyperRotate W γ (hyperRotate W δ x) := by
  obtain ⟨p,rfl⟩ := (hyperMk_isOpenQuotientMap W).surjective x
  rw [hyperRotate_mk,hyperRotate_mk,hyperRotate_mk,← hyperTurn_mul]
  simp

theorem hyperRotate_continuous :
    Continuous (fun z : Circle × HyperOrbit W lam => hyperRotate W z.1 z.2) := by
  have h := (IsOpenQuotientMap.id (X := Circle)).prodMap
    (hyperMk_isOpenQuotientMap W (lam := lam))
  exact h.isQuotientMap.continuous_iff.mpr
    ((hyperMk_isOpenQuotientMap W).continuous.comp ((hyperTurn_continuous W).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)))

theorem hyperRotate_moment (γ : Circle) (x : HyperOrbit W lam) :
    rotationMoment W (hyperRotate W γ x) = rotationMoment W x := by
  obtain ⟨p,rfl⟩ := (hyperMk_isOpenQuotientMap W).surjective x
  exact hyperTurn_moment W (1,γ) p

/-- The diagonal circle level on the uncut quotient times the cutting line. -/
def rotatedLevel (lam : ι → ℤ) (d : ℝ) : Set (HyperOrbit W lam × ℂ) :=
  {x | rotationMoment W x.1 + coordMoment x.2 = d}

def levelRotate (γ : Circle) (x : rotatedLevel W lam d) : rotatedLevel W lam d :=
  ⟨(hyperRotate W γ x.val.1,(γ : ℂ) * x.val.2),by
    change rotationMoment W (hyperRotate W γ x.val.1) + coordMoment ((γ : ℂ) * x.val.2) = d
    rw [hyperRotate_moment,show coordMoment ((γ : ℂ) * x.val.2) = coordMoment x.val.2 by
      simp [coordMoment]]
    exact x.property⟩

theorem levelRotate_one (x : rotatedLevel W lam d) : levelRotate W 1 x = x := by
  apply Subtype.ext
  simp [levelRotate,hyperRotate_one]

theorem levelRotate_mul (γ δ : Circle) (x : rotatedLevel W lam d) :
    levelRotate W (γ*δ) x = levelRotate W γ (levelRotate W δ x) := by
  apply Subtype.ext
  simp [levelRotate,hyperRotate_mul,mul_assoc]

theorem levelRotate_continuous :
    Continuous (fun z : Circle × rotatedLevel W lam d => levelRotate W z.1 z.2) := by
  apply continuous_induced_rng.mpr
  have hx : Continuous (fun z : Circle × rotatedLevel W lam d => z.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  exact ((hyperRotate_continuous W).comp (continuous_fst.prodMk hx.fst)).prodMk
    ((continuous_subtypeVal.comp continuous_fst).mul hx.snd)

end Cutting.Degeneration.Transport

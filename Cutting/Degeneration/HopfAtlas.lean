module

public import Cutting.Degeneration.HopfHermitian
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Topology.Algebra.Projectivization

/-! # The affine representatives of projective space

The distinguished coordinate of a line can vanish. Each of the other
coordinates can in turn be moved to the front and set equal to one.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Projectivization
namespace Cutting.Degeneration.Hopf

variable {κ : Type*}

open Classical in
def exchange : Option κ → V κ → V κ
  | none, z => z
  | some i, z => (z.2 i, fun j => if j = i then z.1 else z.2 j)

theorem exchange_twice (i : Option κ) (z : V κ) :
    exchange i (exchange i z) = z := by
  cases i with
  | none => rfl
  | some i =>
    apply Prod.ext
    · simp [exchange]
    · funext j
      by_cases h : j = i <;> simp [exchange, h]

variable [Fintype κ]

/-- Exchange a chosen homogeneous coordinate with the first one. -/
def swapCoord (i : Option κ) : V κ ≃L[ℂ] V κ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := exchange i
      invFun := exchange i
      left_inv := exchange_twice i
      right_inv := exchange_twice i
      map_add' := by
        intro z w
        cases i with
        | none => rfl
        | some i =>
          apply Prod.ext
          · rfl
          · funext j
            by_cases h : j = i <;> simp [exchange, h]
      map_smul' := by
        intro a z
        cases i with
        | none => rfl
        | some i =>
          apply Prod.ext
          · rfl
          · funext j
            by_cases h : j = i <;> simp [exchange, h] }

@[simp]
theorem swapCoord_swapCoord (i : Option κ) (z : V κ) :
    swapCoord i (swapCoord i z) = z :=
  exchange_twice i z

theorem exists_swapCoord_fst {z : V κ} (hz : z ≠ 0) :
    ∃ i : Option κ, (swapCoord i z).1 ≠ 0 := by
  by_contra! h
  apply hz
  exact Prod.ext (h none) (funext fun j => h (some j))

/-- Representative with distinguished coordinate one. -/
def chartLift (i : Option κ) (w : κ → ℂ) : V κ :=
  swapCoord i (1, w)

@[simp]
theorem swapCoord_chartLift (i : Option κ) (w : κ → ℂ) :
    swapCoord i (chartLift i w) = (1, w) :=
  swapCoord_swapCoord _ _

theorem chartLift_ne_zero (i : Option κ) (w : κ → ℂ) : chartLift i w ≠ 0 := by
  intro h
  have e := swapCoord_chartLift i w
  rw [h, map_zero] at e
  exact zero_ne_one (congrArg Prod.fst e : (0 : ℂ) = 1)

theorem chartLift_contDiff (i : Option κ) : ContDiff ℝ ∞ (chartLift i) :=
  ((swapCoord i).restrictScalars ℝ).contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem chartLift_fderiv (i : Option κ) (w u : κ → ℂ) :
    fderiv ℝ (chartLift i) w u = swapCoord i (0, u) := by
  have h := ((swapCoord i).restrictScalars ℝ).hasFDerivAt.comp w
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))
  exact DFunLike.congr_fun h.fderiv u

/-- The line represented by an affine coordinate. -/
def chartPoint (i : Option κ) (w : κ → ℂ) : Projectivization ℂ (V κ) :=
  mk ℂ (chartLift i w) (chartLift_ne_zero i w)

/-- Dehomogenisation is defined everywhere by the convention that zero has inverse zero.
All local assertions about it require a nonzero denominator. -/
def dehom (i : Option κ) (z : V κ) : κ → ℂ :=
  (swapCoord i z).1⁻¹ • (swapCoord i z).2

@[simp]
theorem dehom_chartLift (i : Option κ) (w : κ → ℂ) :
    dehom i (chartLift i w) = w := by
  simp [dehom]

theorem chartLift_dehom (i : Option κ) (z : V κ) (h : (swapCoord i z).1 ≠ 0) :
    chartLift i (dehom i z) = (swapCoord i z).1⁻¹ • z := by
  apply (swapCoord i).injective
  rw [swapCoord_chartLift, map_smul]
  exact Prod.ext (inv_mul_cancel₀ h).symm rfl

theorem chartPoint_dehom (i : Option κ) (z : V κ) (hz : z ≠ 0)
    (h : (swapCoord i z).1 ≠ 0) : chartPoint i (dehom i z) = mk ℂ z hz := by
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨_, (chartLift_dehom i z h).symm⟩

theorem chartPoint_surj (p : Projectivization ℂ (V κ)) :
    ∃ i w, chartPoint i w = p := by
  obtain ⟨i, h⟩ := exists_swapCoord_fst p.rep_ne_zero
  exact ⟨i, dehom i p.rep, (chartPoint_dehom i p.rep p.rep_ne_zero h).trans p.mk_rep⟩

end Cutting.Degeneration.Hopf

/-! ## Smooth affine charts on the space of lines

Each chart is a partial homeomorphism for the quotient topology.
Its coordinate changes are smooth on their actual overlap, where the
new distinguished coordinate is nonzero.
-/

open scoped ContDiff Manifold
open Projectivization
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

/-- Domain of the ith chart. -/
def chartDomain (i : Option κ) : Set (Projectivization ℂ (V κ)) :=
  {p | (swapCoord i p.rep).1 ≠ 0}

theorem mk_mem_chartDomain (i : Option κ) (z : V κ) (hz : z ≠ 0) :
    mk ℂ z hz ∈ chartDomain i ↔ (swapCoord i z).1 ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ z hz
  change (swapCoord i (mk ℂ z hz).rep).1 ≠ 0 ↔ _
  rw [← ha, Units.smul_def, map_smul]
  simp [a.ne_zero]

theorem isOpen_chartDomain (i : Option κ) : IsOpen (chartDomain i) := by
  apply (isQuotientMap_mk' (K := ℂ) (V := V κ)).isOpen_preimage.mp
  have h : mk' ℂ ⁻¹' chartDomain i =
      {z : {x : V κ // x ≠ 0} | (swapCoord i z.val).1 ≠ 0} :=
    Set.ext fun z => mk_mem_chartDomain i z.val z.property
  rw [h]
  exact isOpen_ne_fun ((swapCoord i).continuous.comp continuous_subtypeVal).fst continuous_const

/-- The affine coordinate of a projective point in chart i. -/
def chartCoord (i : Option κ) (p : Projectivization ℂ (V κ)) : κ → ℂ :=
  dehom i p.rep

theorem chartCoord_mk (i : Option κ) (z : V κ) (hz : z ≠ 0) :
    chartCoord i (mk ℂ z hz) = dehom i z := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ z hz
  unfold chartCoord dehom
  rw [← ha, Units.smul_def, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_inv_rev, mul_smul, inv_smul_smul₀ a.ne_zero]

theorem dehom_contDiffAt (i : Option κ) {z : V κ} (h : (swapCoord i z).1 ≠ 0) :
    ContDiffAt ℝ ∞ (dehom i) z := by
  have hs : ContDiff ℝ ∞ (swapCoord i) := ((swapCoord i).restrictScalars ℝ).contDiff
  exact (hs.fst.contDiffAt.inv h).smul hs.snd.contDiffAt

theorem chartCoord_continuousOn (i : Option κ) : ContinuousOn (chartCoord i) (chartDomain i) := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  induction p using Projectivization.ind with | h z hz =>
  let v : {z : V κ // z ≠ 0} := ⟨z, hz⟩
  apply ((isOpenQuotientMap_mk' (K := ℂ) (V := V κ)).continuousAt_comp_iff
    (g := chartCoord i) (x := v)).mp
  have he : chartCoord i ∘ mk' ℂ = fun u : {z : V κ // z ≠ 0} => dehom i u.val :=
    funext fun u => chartCoord_mk i u.val u.property
  rw [he]
  have hd : ContinuousAt (dehom i) v.val :=
    (dehom_contDiffAt i ((mk_mem_chartDomain i z hz).mp hp)).continuousAt
  have hv : ContinuousAt (Subtype.val : {t : V κ // t ≠ 0} → V κ) v :=
    continuous_subtypeVal.continuousAt
  exact hd.comp_of_eq hv rfl

/-- The usual affine chart with one homogeneous coordinate nonzero. -/
def affineChart (i : Option κ) :
    OpenPartialHomeomorph (Projectivization ℂ (V κ)) (κ → ℂ) where
  toFun := chartCoord i
  invFun := chartPoint i
  source := chartDomain i
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := by
    intro w _
    exact (mk_mem_chartDomain i _ _).mpr (by simp)
  left_inv' := fun p h => (chartPoint_dehom i p.rep p.rep_ne_zero h).trans p.mk_rep
  right_inv' := by
    intro w _
    rw [chartPoint, chartCoord_mk, dehom_chartLift]
  continuousOn_toFun := chartCoord_continuousOn i
  continuousOn_invFun :=
    (continuous_mk (K := ℂ) (chartLift_contDiff i).continuous (chartLift_ne_zero i)).continuousOn
  open_source := isOpen_chartDomain i
  open_target := isOpen_univ

/-- The transition function from i to j. -/
def chartTransition (i j : Option κ) (w : κ → ℂ) : κ → ℂ :=
  dehom j (chartLift i w)

theorem chartTransition_eq (i j : Option κ) (w : κ → ℂ) :
    chartCoord j (chartPoint i w) = chartTransition i j w :=
  chartCoord_mk _ _ _

theorem chartTransition_contDiffAt (i j : Option κ) {w : κ → ℂ}
    (h : (swapCoord j (chartLift i w)).1 ≠ 0) :
    ContDiffAt ℝ ∞ (chartTransition i j) w :=
  (dehom_contDiffAt j h).comp w (chartLift_contDiff i).contDiffAt

/-- The atlas is scoped to this development. -/
scoped instance projectiveChartedSpace :
    ChartedSpace (κ → ℂ) (Projectivization ℂ (V κ)) where
  atlas := Set.range affineChart
  chartAt p := affineChart (exists_swapCoord_fst p.rep_ne_zero).choose
  mem_chart_source p := (exists_swapCoord_fst p.rep_ne_zero).choose_spec
  chart_mem_atlas _ := Set.mem_range_self _

/-- Projective space with its standard smooth real structure. -/
scoped instance projectiveIsManifold :
    IsManifold 𝓘(ℝ, κ → ℂ) ∞ (Projectivization ℂ (V κ)) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ w hw
  have h : chartPoint i w ∈ chartDomain j := hw.1.2
  have he : chartCoord j ∘ chartPoint i = chartTransition i j :=
    funext fun t => chartTransition_eq i j t
  change ContDiffWithinAt ℝ ∞ (chartCoord j ∘ chartPoint i) _ w
  rw [he]
  exact (chartTransition_contDiffAt i j ((mk_mem_chartDomain j _ _).mp h)).contDiffWithinAt

theorem affineChart_mem_maximalAtlas (i : Option κ) :
    affineChart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, κ → ℂ) ∞ (Projectivization ℂ (V κ)) :=
  IsManifold.subset_maximalAtlas (Set.mem_range_self i)

theorem chartCoord_contMDiffOn (i : Option κ) :
    ContMDiffOn 𝓘(ℝ, κ → ℂ) 𝓘(ℝ, κ → ℂ) ∞ (chartCoord i) (chartDomain i) :=
  contMDiffOn_of_mem_maximalAtlas (affineChart_mem_maximalAtlas i)

theorem chartPoint_contMDiff (i : Option κ) :
    ContMDiff 𝓘(ℝ, κ → ℂ) 𝓘(ℝ, κ → ℂ) ∞ (chartPoint i) :=
  fun w => contMDiffAt_symm_of_mem_maximalAtlas (affineChart_mem_maximalAtlas i) (Set.mem_univ w)

end Cutting.Degeneration.Hopf

module

public import Cutting.Degeneration.WallEquivariance
import Mathlib.Topology.CompactOpen

/-!
# Rotations of the cut quotient

The independent rotations commute with the subgroup by which we
divide. They therefore act on each cut quotient. The phase torus is
compact, so a jointly continuous action upstairs descends to a jointly
continuous action downstairs. The formula on representatives identifies
the symmetry of the descended endpoint map.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d t : ℝ}

/-- Pair phases, common product phase and auxiliary phase. -/
abbrev CutPhases (ι : Type*) := (ι → Circle) × Circle × Circle

def phaseCut (θ : CutPhases ι) (x : cutLocus L A d t) : cutLocus L A d t :=
  rotateCut (fun i => Circle.normSq_coe (θ.1 i))
    (Circle.normSq_coe θ.2.1) (Circle.normSq_coe θ.2.2) x

theorem phaseCut_one (x : cutLocus L A d t) : phaseCut 1 x = x :=
  Subtype.ext (jointRotate_one x.val)

theorem phaseCut_mul (θ φ : CutPhases ι) (x : cutLocus L A d t) :
    phaseCut (θ * φ) x = phaseCut θ (phaseCut φ x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext (funext fun i => mul_assoc _ _ _)
    (Prod.ext (funext fun i => ?_)
      (Prod.ext (mul_smul (θ.2.1 : ℂ) (φ.2.1 : ℂ) x.val.2.2.2.1) (mul_assoc _ _ _)))))
  change ((θ.2.1 : ℂ) * φ.2.1) / ((θ.1 i : ℂ) * φ.1 i) * x.val.2.2.1 i =
    (θ.2.1 : ℂ) / θ.1 i * ((φ.2.1 : ℂ) / φ.1 i * x.val.2.2.1 i)
  rw [← div_mul_div_comm, mul_assoc]

theorem continuous_phaseCut :
    Continuous (fun z : CutPhases ι × cutLocus L A d t => phaseCut z.1 z.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z : CutPhases ι × cutLocus L A d t =>
    (z.2.val.1, fun i => (z.1.1 i : ℂ) * z.2.val.2.1 i,
      fun i => (z.1.2.1 : ℂ) / z.1.1 i * z.2.val.2.2.1 i,
      (z.1.2.1 : ℂ) • z.2.val.2.2.2.1, (z.1.2.2 : ℂ) * z.2.val.2.2.2.2))
  fun_prop (disch := intro z; exact Circle.coe_ne_zero _)

variable (K : Subgroup (ι → Circle))

theorem phaseCut_rel (θ : CutPhases ι) (x y : cutLocus L A d t)
    (h : cutMk K x = cutMk K y) : cutMk K (phaseCut θ x) = cutMk K (phaseCut θ y) := by
  obtain ⟨r, hr, γ, hxy⟩ := (cutMk_eq K x y).mp h
  have hs : phaseCut (r, γ, γ) x = y := Subtype.ext hxy
  have he : phaseCut (r, γ, γ) (phaseCut θ x) = phaseCut θ y := by
    rw [← phaseCut_mul, mul_comm, phaseCut_mul, hs]
  exact (cutMk_eq K _ _).mpr ⟨r, hr, γ, congrArg Subtype.val he⟩

/-- The full phase torus acts on each quotient. The subgroup used in
the definition of the quotient acts trivially. -/
def rotateCutOrbit (θ : CutPhases ι) : CutOrbit L A d t K → CutOrbit L A d t K :=
  Quotient.lift (cutMk K ∘ phaseCut θ)
    (fun x y h => phaseCut_rel K θ x y (Quotient.sound h))

theorem rotateCutOrbit_mk (θ : CutPhases ι) (x : cutLocus L A d t) :
    rotateCutOrbit K θ (cutMk K x) = cutMk K (phaseCut θ x) := rfl

theorem rotateCutOrbit_one (u : CutOrbit L A d t K) : rotateCutOrbit K 1 u = u := by
  obtain ⟨x, rfl⟩ := cutMk_surjective K u
  rw [rotateCutOrbit_mk, phaseCut_one]

theorem rotateCutOrbit_mul (θ φ : CutPhases ι) (u : CutOrbit L A d t K) :
    rotateCutOrbit K (θ * φ) u = rotateCutOrbit K θ (rotateCutOrbit K φ u) := by
  obtain ⟨x, rfl⟩ := cutMk_surjective K u
  rw [rotateCutOrbit_mk, rotateCutOrbit_mk, rotateCutOrbit_mk, phaseCut_mul]

theorem rotateCutOrbit_trivial {r : ι → Circle} (hr : r ∈ K) (γ : Circle)
    (u : CutOrbit L A d t K) : rotateCutOrbit K (r, γ, γ) u = u := by
  obtain ⟨x, rfl⟩ := cutMk_surjective K u
  rw [rotateCutOrbit_mk]
  exact ((cutMk_eq K _ _).mpr ⟨r, hr, γ, rfl⟩).symm

theorem continuous_rotateCutOrbit :
    Continuous (fun z : CutPhases ι × CutOrbit L A d t K => rotateCutOrbit K z.1 z.2) :=
  (cutMk_isQuotientMap K).continuous_lift_prod_right
    ((continuous_cutMk K).comp continuous_phaseCut)

variable {F : ℝ → cutLocus L A d 1 → Ambient ι κ} {c : ι → ℂ}

/-- This applies directly to the map and the formula on representatives
supplied by `CutFlow.descends`. -/
theorem CutFlow.descended_rotate (H : CutFlow L A d F) (hL : Function.Injective L)
    (hu : CutUnique L A d) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
    (K : Subgroup (ι → Circle)) {f : CutOrbit L A d 1 K → CutOrbit L A d 0 K}
    (hf : ∀ a, f (cutMk K a) = cutMk K (H.toCentral hL haxis hc a))
    (θ : CutPhases ι) (u : CutOrbit L A d 1 K) :
    f (rotateCutOrbit K θ u) = rotateCutOrbit K θ (f u) := by
  obtain ⟨x, rfl⟩ := cutMk_surjective K u
  rw [rotateCutOrbit_mk, hf, hf, rotateCutOrbit_mk]
  exact congrArg (cutMk K) (H.toCentral_rotate hL hu haxis hc
    (fun i => Circle.normSq_coe (θ.1 i)) (Circle.normSq_coe θ.2.1)
    (Circle.normSq_coe θ.2.2) x).symm

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.CutActions
import Cutting.Degeneration.VaryingSigns

/-!
# The union of regular levels in the cut

The pair differences descend to the quotient in every fibre. Strict
slack and avoidance of the finitely many walls are open conditions on
these differences. Density upstairs implies density on the quotient.
-/

@[expose] public noncomputable section

open Set Cutting.Hypertoric

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d t : ℝ}
variable (K : Subgroup (ι → Circle))

/-- The residual pair differences on the whole quotient. -/
def cutBalance : CutOrbit L A d t K → (ι → ℝ) :=
  Quotient.lift (fun x => balance x.val) (by
    rintro x y ⟨r, _, γ, hxy⟩
    have hb := rotateAmbient_mem_levelAt (r := fun i => (r i : ℂ))
      (fun i => Circle.normSq_coe (r i)) (Circle.normSq_coe γ) (Circle.normSq_coe γ)
      x.property.1
    rw [← hxy]
    exact hb.1.2.1.symm)

theorem cutBalance_mk (x : cutLocus L A d t) :
    cutBalance K (cutMk K x) = balance x.val := rfl

theorem continuous_cutBalance :
    Continuous (cutBalance (L := L) (A := A) (d := d) (t := t) K) :=
  (cutMk_isQuotientMap K).continuous_iff.mpr (balance_continuous.comp continuous_subtypeVal)

theorem cutBalance_rotate (θ : CutPhases ι) (u : CutOrbit L A d t K) :
    cutBalance K (rotateCutOrbit K θ u) = cutBalance K u := by
  obtain ⟨x, rfl⟩ := cutMk_surjective K u
  exact (rotateAmbient_mem_levelAt (fun i => Circle.normSq_coe (θ.1 i))
    (Circle.normSq_coe θ.2.1) (Circle.normSq_coe θ.2.2) x.property.1).1.2.1

def regularCut (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d t : ℝ)
    (K : Subgroup (ι → Circle)) : Set (CutOrbit L A d t K) :=
  {u | RegularLevel (cutBalance K u) d}

theorem cutMk_mem_regularCut (x : cutLocus L A d t) :
    cutMk K x ∈ regularCut L A d t K ↔ RegularLevel (balance x.val) d := Iff.rfl

theorem rotateCutOrbit_mem_regularCut (θ : CutPhases ι) (u : CutOrbit L A d t K) :
    rotateCutOrbit K θ u ∈ regularCut L A d t K ↔ u ∈ regularCut L A d t K := by
  simp only [regularCut, mem_ofPred_eq, cutBalance_rotate]

theorem isOpen_regularCut (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d t : ℝ)
    (K : Subgroup (ι → Circle)) : IsOpen (regularCut L A d t K) := by
  have hb : Continuous (cutBalance (L := L) (A := A) (d := d) (t := t) K) :=
    continuous_cutBalance K
  have hs : Continuous (realSlack (ι := ι)) := by
    unfold realSlack
    fun_prop
  simp only [regularCut, RegularLevel, ofPred_and, ofPred_forall]
  exact (isOpen_lt (hs.comp hb) continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_ne_fun ((continuous_apply i).comp hb) continuous_const)

theorem dense_regularCut (hd : Dense {x : cutLocus L A d t | RegularLevel (balance x.val) d}) :
    Dense (regularCut L A d t K) := by
  refine ((cutMk_surjective K).denseRange.dense_image (continuous_cutMk K) hd).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hx

end Cutting.Degeneration.Transport

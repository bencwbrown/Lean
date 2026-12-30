module

public import Cutting.Degeneration.CutOrbit
public import Cutting.Degeneration.ReducedMoments
import Cutting.Degeneration.VaryingSigns

/-!
# The retained moments on the central cut

The pair differences and the coordinate moments of y and U are
constant along every cut orbit. Their values therefore define a
continuous map even at singular residual levels.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def cutMomentMap (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d : ℝ)
    (K : Subgroup (ι → Circle)) : CutOrbit L A d 0 K → (ι → ℝ) × (Option κ → ℝ) :=
  Quotient.lift (fun a => (balance a.val, tailMoment a.val)) (by
    rintro x y ⟨r,_,γ,he⟩
    have hb := rotateAmbient_mem_levelAt (r := fun i => (r i : ℂ))
      (fun i => Circle.normSq_coe (r i)) (Circle.normSq_coe γ) (Circle.normSq_coe γ)
      x.property.1
    rw [← he]
    refine Prod.ext hb.1.2.1.symm (funext fun j => ?_)
    have hm (z : ℂ) : coordMoment z = coordMoment ((γ : ℂ) * z) := by
      rw [coordMoment, coordMoment, map_mul, Circle.normSq_coe, one_mul]
    cases j with
    | none => exact hm x.val.2.2.2.2
    | some i => exact hm (x.val.2.2.2.1 i))

theorem cutMomentMap_mk {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ}
    (K : Subgroup (ι → Circle)) (a : cutLocus L A d 0) :
    cutMomentMap L A d K (cutMk K a) = (balance a.val, tailMoment a.val) := rfl

theorem continuous_cutMomentMap (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d : ℝ)
    (K : Subgroup (ι → Circle)) : Continuous (cutMomentMap L A d K) := by
  apply (cutMk_isQuotientMap K).continuous_iff.mpr
  exact (balance_continuous.prodMk (tailMoment_smooth ι κ).continuous).comp continuous_subtypeVal

end Cutting.Degeneration.Transport

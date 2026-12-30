module

public import Cutting.Degeneration.HopfOrbit
public import Cutting.Degeneration.PairSection
public import Cutting.Degeneration.RegularTransport

/-!
# Restoring the pairs over the central fibre

The last circle acts on the axis variable, the auxiliary coordinate and
the free transverse coordinates. We use the index none for the auxiliary
coordinate and some j for the j-th transverse coordinate. The first
reduction has a smooth section even when the axis variable vanishes.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {c : ι → ℂ} {d : ℝ}

theorem joint_amount_eq (a : Ambient ι κ) (p : Hopf.V (Option κ))
    (hm : balance a = ℓ)
    (hp : ∀ i, a.2.1 i * a.2.2.1 i = c i * p.1)
    (hy : p.2 none = a.2.2.2.2) (hu : ∀ j, p.2 (some j) = a.2.2.2.1 j) :
    cuttingMoment (Option κ) (centralMoment ℓ c ∘ Complex.normSq) p = amount a := by
  have he : ∀ i, coordMoment (a.2.1 i) - coordMoment (a.2.2.1 i) = ℓ i :=
    fun i => congrFun hm i
  simp only [cuttingMoment, Function.comp_apply, centralMoment_eq he hp, Fintype.sum_option,
    hy, hu, amount, add_assoc]

/-- The original cutting equation becomes precisely the remaining circle
level after taking the pair products. -/
theorem joint_central_mem (_h : RegularLevel ℓ d) (a : levelAt L ℓ d 0)
    (p : Hopf.V (Option κ))
    (hp : ∀ i, a.val.2.1 i * a.val.2.2.1 i = c i * p.1)
    (hy : p.2 none = a.val.2.2.2.2) (hu : ∀ j, p.2 (some j) = a.val.2.2.2.1 j) :
    p ∈ Hopf.centralLevel (Option κ) ℓ c d :=
  (joint_amount_eq a.val p a.property.1.2.1 hp hy hu).trans a.property.1.2.2

/-- Restore each pair by fixing the phase of its prescribed nonzero entry. -/
def jointSection (h : RegularLevel ℓ d) (haxis : L (1,0) = c)
    (p : Hopf.centralLevel (Option κ) ℓ c d) : levelAt L ℓ d 0 := by
  let a : Ambient ι κ := (0, fun i => sectionZ (ℓ i) (c i) p.val.1,
    fun i => sectionW (ℓ i) (c i) p.val.1, fun j => p.val.2 (some j), p.val.2 none)
  have hp (i : ι) : a.2.1 i * a.2.2.1 i = c i * p.val.1 :=
    section_product (h.2 i) _ _
  have hm : balance a = ℓ := funext fun i => section_moment (h.2 i) _ _
  refine ⟨a, ⟨⟨(p.val.1,0), ?_, ?_⟩, hm, ?_⟩, Complex.ofReal_zero.symm⟩
  · have he : (p.val.1, (0 : κ → ℂ)) = p.val.1 • (1, (0 : κ → ℂ)) := by
      simp
    rw [he, map_smul, haxis]
    exact funext fun i => (hp i).trans (mul_comm _ _)
  · simp only [a, smul_zero, zero_smul]
  · exact (joint_amount_eq a p.val hm hp rfl (fun _ => rfl)).symm.trans p.property

/-- A smooth family of points of the last circle level admits a smooth
choice of all the original coordinates. -/
theorem jointSection_smooth (h : RegularLevel ℓ d) (haxis : L (1,0) = c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Hopf.centralLevel (Option κ) ℓ c d} {x : E}
    (hg : ContDiffAt ℝ ∞ (fun y => (g y).val) x) :
    ContDiffAt ℝ ∞ (fun y => (jointSection h haxis (g y)).val) x := by
  have hq := hg.fst
  have hz : ContDiffAt ℝ ∞ (fun y i => sectionZ (ℓ i) (c i) (g y).val.1) x :=
    contDiffAt_pi.mpr fun i => (sectionZ_contDiff (h.2 i) (c i)).contDiffAt.comp x hq
  have hw : ContDiffAt ℝ ∞ (fun y i => sectionW (ℓ i) (c i) (g y).val.1) x :=
    contDiffAt_pi.mpr fun i => (sectionW_contDiff (h.2 i) (c i)).contDiffAt.comp x hq
  have hu : ContDiffAt ℝ ∞ (fun y j => (g y).val.2 (some j)) x :=
    contDiffAt_pi.mpr fun j => contDiffAt_pi.mp hg.snd (some j)
  exact contDiffAt_const.prodMk (hz.prodMk (hw.prodMk (hu.prodMk (contDiffAt_pi.mp hg.snd none))))

theorem continuous_jointSection (h : RegularLevel ℓ d) (haxis : L (1,0) = c) :
    Continuous (jointSection h haxis) := by
  have hp : Continuous (fun p : Hopf.centralLevel (Option κ) ℓ c d => p.val) :=
    continuous_subtypeVal
  have hz := continuous_pi fun i => (sectionZ_contDiff (h.2 i) (c i)).continuous.comp hp.fst
  have hw := continuous_pi fun i => (sectionW_contDiff (h.2 i) (c i)).continuous.comp hp.fst
  have hu := continuous_pi fun j => (continuous_apply (some j)).comp hp.snd
  have hy := (continuous_apply none).comp hp.snd
  exact continuous_induced_rng.mpr
    (continuous_const.prodMk (hz.prodMk (hw.prodMk (hu.prodMk hy))))

end Cutting.Degeneration.Transport

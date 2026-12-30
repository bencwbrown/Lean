module

public import Cutting.Degeneration.ReducedMoments
public import Cutting.Degeneration.RegularPullback
public import Cutting.Degeneration.ProjectiveMoment

/-!
# A common system over the regular balances

The same endpoint map works for all regular initial data. Record the
balance at the source and read the auxiliary and transverse moments at
the endpoint. The resulting map on the regular locus upstairs restricts
to the prescribed moment map on each joint quotient.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ} {c : ι → ℂ}

/-- Include one joint level in the union over regular balances. -/
def includeLevel (h : RegularLevel ℓ d) (a : levelAt L ℓ d s) : regularLocus L d s := by
  refine ⟨a.val, ?_⟩
  change a.val ∈ levelAt L (balance a.val) d s ∧ RegularLevel (balance a.val) d
  rw [a.property.1.2.1]
  exact ⟨a.property,h⟩

/-- One map on the full regular part of the cut level before quotienting. -/
def commonMoments (hL : Function.Injective L) (d : ℝ) (a : regularLocus L d 1) :
    (ι → ℝ) × (Option κ → ℝ) :=
  (balance a.val, tailMoment (regularLocusHomeomorph hL d (s := 1) (r := 0)
    ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ a).val)

theorem commonMoments_continuous (hL : Function.Injective L) (d : ℝ) :
    Continuous (commonMoments hL d) := by
  let e := regularLocusHomeomorph hL d (s := 1) (r := 0) ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩
  exact (balance_continuous.comp continuous_subtypeVal).prodMk
    ((tailMoment_smooth ι κ).continuous.comp (continuous_subtypeVal.comp e.continuous))

theorem commonMoments_aux (hL : Function.Injective L) (d : ℝ) (a : regularLocus L d 1) :
    (commonMoments hL d a).2 none = coordMoment a.val.2.2.2.2 :=
  (moveRegular_spec hL d ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ a).2.2

/-- Smoothness along arbitrary smooth parametrisations of the regular
locus, even if their residual values vary. -/
theorem commonMoments_smooth (hL : Function.Injective L) (d : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → regularLocus L d 1) {x : E}
    (hf : ContDiffAt ℝ ∞ (fun y => (f y).val) x) :
    ContDiffAt ℝ ∞ (commonMoments hL d ∘ f) x := by
  have hb : ContDiff ℝ ∞ (balance (ι := ι) (κ := κ)) := by
    have hc := coordMoment_contDiff
    unfold balance
    fun_prop
  have he := (regularLocus_pullback hL d (s := 1) (r := 0)
    ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ f hf).1
  exact (hb.contDiffAt.comp x hf).prodMk ((tailMoment_smooth ι κ).contDiffAt.comp x he)

theorem commonMoments_level (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (a : levelAt L ℓ d 1) :
    commonMoments hL d (includeLevel h a) = (ℓ, tailMoment (regularEndpoint hL h a).val) := by
  let e := regularLocusHomeomorph hL d (s := 1) (r := 0) ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩
  have ht : FieldTransport L (balance a.val) (1 - 0) a.val (e (includeLevel h a)).val :=
    (moveRegular_spec hL d ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ (includeLevel h a)).1
  rw [a.property.1.2.1, sub_zero] at ht
  exact Prod.ext a.property.1.2.1 (congrArg tailMoment (ht.unique hL (regularEndpoint_spec hL h a)))

variable [Nonempty ι]

/-- The moment map on every regular reduction is the restriction of
one map followed by passage to joint orbits. -/
theorem commonMoments_restriction (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) (a : levelAt L ℓ d 1) :
    commonMoments hL d (includeLevel h a) =
      (ℓ, modelMoment (sourcePresentation hL h haxis hc) (d - realSlack ℓ) (jointMk a)) := by
  rw [commonMoments_level, source_moment_project]

/-- The image includes every simplex face over every regular balance.
The balance variables here are the full split coordinates. -/
theorem commonMoments_range (hL : Function.Injective L) (d : ℝ)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) :
    Set.range (commonMoments hL d) =
      {p | RegularLevel p.1 d ∧ p.2 ∈ momentSimplex (Option κ) (d - realSlack p.1)} := by
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    let z : levelAt L (balance a.val) d 1 := ⟨a.val,a.property.1⟩
    have he := commonMoments_restriction hL a.property.2 haxis hc z
    refine ⟨a.property.2, ?_⟩
    change (commonMoments hL d (includeLevel a.property.2 z)).2 ∈
      momentSimplex (Option κ) (d - realSlack (balance a.val))
    rw [he]
    exact toricMoment_mem (sub_pos.mpr a.property.2.1) _
  · obtain ⟨ℓ,m⟩ := p
    rintro ⟨h,hm⟩
    change RegularLevel ℓ d at h
    have hs : m ∈ Set.range (toricMoment (κ := Option κ) (d - realSlack ℓ)) := by
      rw [toricMoment_range _ (sub_pos.mpr h.1)]
      exact hm
    obtain ⟨q,rfl⟩ := hs
    obtain ⟨z,rfl⟩ := (sourcePresentation hL h haxis hc).surjective q
    obtain ⟨a,rfl⟩ := jointMk_surjective z
    exact ⟨includeLevel h a, commonMoments_restriction hL h haxis hc a⟩

end Cutting.Degeneration.Transport

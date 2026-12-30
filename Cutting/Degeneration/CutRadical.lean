module

public import Cutting.Degeneration.CutVertical
public import Cutting.Degeneration.FamilyVelocity
public import Cutting.Degeneration.VerticalLift
public import Cutting.Degeneration.TransportFlat
public import Cutting.Degeneration.MetricDual
import Mathlib.Tactic.Ring

/-!
# The kernel of the two-form on a regular cut

Only the compact gauge directions are in the kernel. We remove the
metric projection of a candidate kernel vector onto those directions.
The complex rotation of the remainder is then an admissible test vector,
and the pairing with it gives the squared length of the remainder.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ κ : Type} [Fintype ι] [Fintype κ]

/-- The infinitesimal action of the compact kernel and the cutting circle. -/
def gaugePlane (W : σ → ι → ℤ) (p : Ambient ι κ) : Submodule ℝ (Ambient ι κ) where
  carrier := {v | ∃ (r : ι → ℝ) (c : ℝ), (∀ j, ∑ i, (W j i : ℝ) * r i = 0) ∧
    v = gaugeVelocity p r c}
  zero_mem' := by
    refine ⟨0, 0, by simp, ?_⟩
    simp [gaugeVelocity, weightVelocity]
    rfl
  add_mem' := by
    rintro _ _ ⟨r, c, hr, rfl⟩ ⟨s, d, hs, rfl⟩
    refine ⟨r + s, c + d, ?_, ?_⟩
    · intro j
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hr, hs, add_zero]
    refine Prod.ext (by simp [gaugeVelocity, weightVelocity]) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun j => ?_) ?_)))
    all_goals
      simp [gaugeVelocity, weightVelocity]
      ring
  smul_mem' := by
    rintro a _ ⟨r, c, hr, rfl⟩
    refine ⟨a • r, a * c, ?_, ?_⟩
    · intro j
      simp only [Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm (W j _ : ℝ) a]
      rw [← Finset.mul_sum, hr, mul_zero]
    refine Prod.ext (by simp [gaugeVelocity, weightVelocity]) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun j => ?_) ?_)))
    all_goals
      simp [gaugeVelocity, weightVelocity, Complex.real_smul]
      ring

/-- Tangency to the family at fixed parameter, with only the compact
gauge moments fixed. The residual moment value is allowed to vary. -/
def ReducedTangent (L : Axis κ →L[ℂ] (ι → ℂ)) (W : σ → ι → ℤ) (p v : Ambient ι κ) : Prop :=
  FamilyVelocity L p v ∧ v.1 = 0 ∧ ∀ w ∈ gaugePlane W p, flatForm ι κ ![v,w] = 0

private theorem orthogonal_part (S : Submodule ℝ (Ambient ι κ)) (v : Ambient ι κ) :
    ∃ b ∈ S, ∀ w ∈ S, flatMetric ι κ (v - b) w = 0 := by
  let G := (flatMetric ι κ).bilinearComp S.subtypeL S.subtypeL
  let η := (flatMetric ι κ v).comp S.subtypeL
  have hG (u : S) (hu : u ≠ 0) : 0 < G u u :=
    flatMetric_pos (show u.val ≠ 0 from fun h => hu (Subtype.ext h))
  let b := metricDual G η
  refine ⟨b.val, b.property, fun w hw => ?_⟩
  rw [map_sub]
  change flatMetric ι κ v w - flatMetric ι κ b.val w = 0
  rw [sub_eq_zero]
  exact (metricDual_spec hG η (⟨w,hw⟩ : S)).symm

variable {L : Axis κ →L[ℂ] (ι → ℂ)} {W : σ → ι → ℤ} {ℓ : ι → ℝ} {d t : ℝ}
variable {p v b : Ambient ι κ}

private theorem rotated_difference (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hp : p ∈ levelAt L ℓ d t) (hv : FamilyVelocity L p v) (hg : b ∈ gaugePlane W p) :
    FamilyVelocity L p (Complex.I • (v - b)) := by
  obtain ⟨r, c, _, rfl⟩ := hg
  obtain ⟨R, hR⟩ := decoder_exists hL
  have hpatch := joint_subset_patch h hp.1
  have hb : readChart R ℓ p ∈ domain ι κ := hpatch.2
  have ha (X) : FamilyVelocity L p X ↔ ∃ u, chartTangent L ℓ (readChart R ℓ p) u = X := by
    simpa only [write_read hR hpatch] using familyVelocity_iff hL ℓ hb X
  obtain ⟨u, hu⟩ := (ha v).mp hv
  obtain ⟨w, _, hw⟩ := weightVelocity_lift L ℓ hb (fun i => Complex.I * (r i : ℂ))
    (Complex.I * (c : ℂ)) (Complex.I * (c : ℂ))
  rw [write_read hR hpatch] at hw
  apply (ha _).mpr
  refine ⟨Complex.I • (u - w), ?_⟩
  rw [chartTangent_complex L ℓ hb, map_sub, hu]
  exact congrArg (fun z => Complex.I • (v - z)) hw

/-- Quotienting by the compact gauge directions removes the entire radical. -/
theorem cut_radical (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hp : p ∈ levelAt L ℓ d t) (hv : ReducedTangent L W p v) :
    (∀ w, ReducedTangent L W p w → flatForm ι κ ![v,w] = 0) ↔ v ∈ gaugePlane W p := by
  constructor
  · intro hr
    obtain ⟨b, hb, ho⟩ := orthogonal_part (gaugePlane W p) v
    have h₁ : b.1 = 0 := by obtain ⟨r, c, _, rfl⟩ := hb; rfl
    have ht : ReducedTangent L W p (Complex.I • (v - b)) := by
      refine ⟨rotated_difference hL h hp hv.1 hb, by simp [hv.2.1, h₁], fun w hw => ?_⟩
      rw [cut_flat_swap, flatForm_eq_metric, flatMetric_I, flatMetric_symm w _, ho w hw, neg_zero]
    have hvr := hr _ ht
    rw [flatForm_eq_metric, flatMetric_I] at hvr
    have he : flatMetric ι κ (v - b) (v - b) = 0 := by
      rw [map_sub (flatMetric ι κ) v b]
      change flatMetric ι κ v (v - b) - flatMetric ι κ b (v - b) = 0
      rw [hvr, flatMetric_symm b _, ho b hb, sub_zero]
    have hvb : v = b := sub_eq_zero.mp (by
      by_contra hn
      exact (flatMetric_pos hn).ne' he)
    rwa [hvb]
  intro hvb w hw
  rw [cut_flat_swap, hw.2.2 v hvb, neg_zero]

end Cutting.Degeneration.Transport

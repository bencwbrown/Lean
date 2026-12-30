module

public import Cutting.Degeneration.BoundedLift
public import Cutting.Degeneration.FlatTravel
public import Cutting.Degeneration.PositiveGradient
public import Cutting.Degeneration.PositiveMoments
public import Cutting.Degeneration.RegularAgreement

/-!
# The gradient inequality and positive-time trajectories

The variable t is the remaining real parameter, so the derivative
with respect to t is the negative of the elapsed-time field. The
positive-time problem contains no data at zero. No hypothesis on
the balance or separation from its walls is imposed.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

open Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {c : ι → ℂ} {p : Ambient ι κ} {t d : ℝ}

/-- A single gradient inequality for every balance at the given cut
level. In particular it applies at points outside all the sign charts. -/
def CutGradientBound (L : Axis κ →L[ℂ] (ι → ℂ)) (d : ℝ) (R : GradientRate) : Prop :=
  ∀ {p : Ambient ι κ} {t : ℝ}, p ∈ family L → amount p = d →
    p.1 = (t : ℂ) → t ∈ Ioc (0 : ℝ) (1/2) → R.lower t ≤ Real.sqrt (familyGradSq L p)

theorem family_gradient_inequality (hL : Function.Injective L)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) (d : ℝ) :
    ∃ R : GradientRate, R.γ = 1/2 ∧ CutGradientBound L d R := by
  obtain ⟨R,hγ,hg⟩ := split_gradient_bound haxis hc d
  refine ⟨R,hγ,?_⟩
  intro p t hp hd he ht
  exact hg hp hd he ht
    (positive_gradient_spec hL hp (he.trans_ne (Complex.ofReal_ne_zero.mpr ht.1.ne')))

/-- Use the actual normalised gradient equation. Only membership in
the family, the parameter and the initial cutting moment are given. -/
structure PositiveFlow (L : Axis κ →L[ℂ] (ι → ℂ)) (d : ℝ) {X : Type*}
    (F : ℝ → X → Ambient ι κ) : Prop where
  initial : ∀ x, amount (F 1 x) = d
  mem : ∀ x t, t ∈ Ioc (0 : ℝ) 1 → F t x ∈ family L
  parameter : ∀ x t, t ∈ Ioc (0 : ℝ) 1 → (F t x).1 = (t : ℂ)
  derivative : ∀ x t, t ∈ Ioc (0 : ℝ) 1 →
    HasDerivAt (fun u => F u x) (-(familyField L (F t x))) t

namespace PositiveFlow

variable {X : Type*} {F : ℝ → X → Ambient ι κ} {R : GradientRate}
variable (H : PositiveFlow L d F) (hL : Function.Injective L)
include H hL

theorem moments (x : X) (ht : t ∈ Ioc (0 : ℝ) 1) :
    balance (F t x) = balance (F 1 x) ∧ amount (F t x) = d ∧
      coordMoment (F t x).2.2.2.2 = coordMoment (F 1 x).2.2.2.2 := by
  have hm := positive_moments (f := fun u => F u x) (H.mem x)
    (fun s hs => positive_gradient_spec hL (H.mem x s hs)
      ((H.parameter x s hs).trans_ne (Complex.ofReal_ne_zero.mpr hs.1.ne')))
    (H.derivative x) (H.parameter x) ht
  exact ⟨hm.1,hm.2.1.trans (H.initial x),hm.2.2⟩

theorem level (x : X) (ht : t ∈ Ioc (0 : ℝ) 1) :
    F t x ∈ levelAt L (balance (F 1 x)) d t := by
  have hm := H.moments hL x ht
  exact ⟨⟨H.mem x t ht,hm.1,hm.2.1⟩,H.parameter x t ht⟩

theorem speed (hb : CutGradientBound L d R) : SpeedBound F R (1/2) := by
  refine ⟨by norm_num,?_⟩
  intro x t ht
  have h : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1,ht.2.trans (by norm_num)⟩
  have hp := H.level hL x h
  refine ⟨_, H.derivative x t h, ?_⟩
  rw [flatSpeed_neg]
  exact flatSpeed_familyField_le (R.lower_pos ht.1) (hb hp.1.1 hp.1.2.2 hp.2 ht)

theorem square_root (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) :
    ∃ R : GradientRate, R.γ = 1/2 ∧ SpeedBound F R (1/2) := by
  obtain ⟨R,hγ,hg⟩ := family_gradient_inequality hL haxis hc d
  exact ⟨R,hγ,H.speed hL hg⟩

/-- The limiting point satisfies the central equations and retains
all the moments, even when the starting point is on a wall. -/
theorem central (x : X) (hlim : Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (endpoint F x))) :
    endpoint F x ∈ levelAt L (balance (F 1 x)) d 0 ∧
      coordMoment (endpoint F x).2.2.2.2 = coordMoment (F 1 x).2.2.2.2 := by
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  refine ⟨⟨(joint_closed hL _ _).mem_of_tendsto hlim
    (hpos.mono fun _ hs => (H.level hL x hs).1), ?_⟩,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq hlim.fst_nhds
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hpos.mono fun s hs => H.parameter x s hs)
  · exact tendsto_nhds_unique_of_eventuallyEq
      (coordMoment_contDiff.continuous.continuousAt.tendsto.comp hlim.snd_nhds.snd_nhds.snd_nhds.snd_nhds)
      tendsto_const_nhds (hpos.mono fun _ hs => (H.moments hL x hs).2.2)

theorem agrees {ℓ : ι → ℝ} (h : RegularLevel ℓ d) (x : X)
    (a : levelAt L ℓ d 1) (ha : F 1 x = a.val) :
    endpoint F x = (regularEndpoint hL h a).val := by
  have hm (t) (ht : t ∈ Ioc (0 : ℝ) 1) : F t x ∈ levelAt L ℓ d t := by
    have he := H.level hL x ht
    rwa [ha,a.property.1.2.1] at he
  exact (regular_agreement hL h a (fun t => F t x) ha hm (H.derivative x)).limUnder_eq

end PositiveFlow

end Cutting.Degeneration.Transport

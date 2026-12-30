module

public import Cutting.Degeneration.PairTangent
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-! # The family carrying the ambient metric of Theorem 3.1

An ambient point has entries (τ,z,w,U,y). In the graph presentation
we also record (q,v) with L(q,v) = zw. Injectivity of L makes this a
redundant coordinate, recovered by a fixed linear map. The graph and
its projection use the same parameter, even at both endpoints.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

abbrev Axis (κ : Type*) := ℂ × (κ → ℂ)
abbrev Ambient (ι κ : Type*) := ℂ × (ι → ℂ) × (ι → ℂ) × (κ → ℂ) × ℂ
abbrev Graph (ι κ : Type*) := Ambient ι κ × Axis κ
abbrev Free (ι κ : Type*) := (ι → ℂ) × Axis κ × ℂ
abbrev Model (ι κ : Type*) := ℂ × Free ι κ

def products (a : Ambient ι κ) : ι → ℂ := fun i => a.2.1 i * a.2.2.1 i

def balance (a : Ambient ι κ) : ι → ℝ :=
  fun i => coordMoment (a.2.1 i) - coordMoment (a.2.2.1 i)

def amount (a : Ambient ι κ) : ℝ :=
  (∑ i, coordMoment (a.2.2.1 i)) + coordMoment a.2.2.2.2 +
    ∑ j, coordMoment (a.2.2.2.1 j)

/-- The equations in the metric coordinates. We keep the transverse
component of the preimage v distinct from the free coordinate s. -/
def family (L : Axis κ →L[ℂ] (ι → ℂ)) : Set (Ambient ι κ) :=
  {a | ∃ b : Axis κ, products a = L b ∧ (1 - a.1) • b.2 = a.1 • a.2.2.2.1}

def joint (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (d : ℝ) : Set (Ambient ι κ) :=
  {a | a ∈ family L ∧ balance a = ℓ ∧ amount a = d}

/-- Choose the entry of each pair prescribed by the sign of ℓ. -/
def chosen (ℓ : ι → ℝ) (a : Ambient ι κ) (i : ι) : ℂ :=
  if 0 < ℓ i then a.2.1 i else a.2.2.1 i

def good (ℓ : ι → ℝ) : Set (Ambient ι κ) := {a | ∀ i, chosen ℓ a i ≠ 0}

def patch (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) := family L ∩ good ℓ

variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ}

theorem products_smooth : ContDiff ℂ ∞ (products (ι := ι) (κ := κ)) := by
  unfold products
  fun_prop

theorem chosen_smooth (ℓ : ι → ℝ) : ContDiff ℂ ∞ (chosen (κ := κ) ℓ) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold chosen
  split <;> fun_prop

theorem good_open (ℓ : ι → ℝ) : IsOpen (good (κ := κ) ℓ) := by
  have hc := (chosen_smooth (κ := κ) ℓ).continuous
  simp only [good, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun ((continuous_apply i).comp hc) continuous_const

theorem joint_bound (h : RegularLevel ℓ d) {a : Ambient ι κ} (ha : a ∈ joint L ℓ d) (i : ι) :
    2 * |ℓ i| ≤ Complex.normSq (chosen ℓ a i) ∧ chosen ℓ a i ≠ 0 := by
  have hm : coordMoment (a.2.1 i) - coordMoment (a.2.2.1 i) = ℓ i := congrFun ha.2.1 i
  rcases regular_pair_chart hm rfl (h.2 i) with ht | ht
  · rw [chosen, ite_eq_left ht.1, abs_of_pos ht.1]
    exact ⟨ht.2.1, ht.2.2.1⟩
  · rw [chosen, ite_eq_right (not_lt.mpr ht.1.le), abs_of_neg ht.1, mul_neg, ← neg_mul]
    exact ⟨ht.2.1, ht.2.2.1⟩

theorem joint_subset_patch (h : RegularLevel ℓ d) : joint L ℓ d ⊆ patch L ℓ :=
  fun _ ha => ⟨ha.1, fun i => (joint_bound h ha i).2⟩

omit [Fintype κ] in
/-- A linear extension of the inverse on the image of L. -/
theorem decoder_exists (hL : Function.Injective L) :
    ∃ R : (ι → ℂ) →L[ℂ] Axis κ, Function.LeftInverse R L := by
  obtain ⟨f, hf⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hL)
  exact ⟨f.toContinuousLinearMap, fun b => DFunLike.congr_fun hf b⟩

def attach (R : (ι → ℂ) →L[ℂ] Axis κ) (a : Ambient ι κ) : Graph ι κ :=
  (a, R (products a))

theorem attach_smooth (R : (ι → ℂ) →L[ℂ] Axis κ) :
    ContDiff ℂ ∞ (attach R) :=
  contDiff_id.prodMk (R.contDiff.comp products_smooth)

omit [Fintype ι] [Fintype κ] in
theorem recover {R : (ι → ℂ) →L[ℂ] Axis κ} (hR : Function.LeftInverse R L)
    {a : Ambient ι κ} (ha : a ∈ family L) :
    products a = L (R (products a)) ∧
      (1 - a.1) • (R (products a)).2 = a.1 • a.2.2.2.1 := by
  obtain ⟨b, hb, hv⟩ := ha
  rw [hb, hR b]
  exact ⟨rfl, hv⟩

end Cutting.Degeneration.Transport

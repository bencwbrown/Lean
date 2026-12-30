module

public import Cutting.Degeneration.TransportHomeomorph
public import Cutting.Degeneration.VaryingSigns

/-!
# A single homeomorphism over the regular locus upstairs

The sign chart and the differential equation remain the same on a
neighbourhood of each regular balance. This gives continuity as the
balance varies, with no lower bound uniform across chambers.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {b : Model ι κ}

open Filter Topology
variable {d s r : ℝ}

/-- All regular balances at cut level d and real parameter s, before
the compact quotient. -/
def regularLocus (L : Axis κ →L[ℂ] (ι → ℂ)) (d s : ℝ) : Set (Ambient ι κ) :=
  {a | a ∈ levelAt L (balance a) d s ∧ RegularLevel (balance a) d}

def moveRegular (hL : Function.Injective L) (d : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (a : regularLocus L d s) : regularLocus L d r := by
  let y := moveLevel hL a.property.2 hs hr ⟨a.val, a.property.1⟩
  have hm : balance y.val = balance a.val := y.property.1.2.1
  refine ⟨y.val, ?_⟩
  unfold regularLocus
  simp only [Set.mem_ofPred_eq, hm]
  exact ⟨y.property, a.property.2⟩

theorem moveRegular_spec (hL : Function.Injective L) (d : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (a : regularLocus L d s) :
    FieldTransport L (balance a.val) (s-r) a.val (moveRegular hL d hs hr a).val ∧
    balance (moveRegular hL d hs hr a).val = balance a.val ∧
    coordMoment (moveRegular hL d hs hr a).val.2.2.2.2 = coordMoment a.val.2.2.2.2 := by
  let x : levelAt L (balance a.val) d s := ⟨a.val, a.property.1⟩
  exact ⟨moveLevel_spec hL a.property.2 hs hr x,
    (moveLevel hL a.property.2 hs hr x).property.1.2.1,
    regularTransport_aux hL a.property.2 hs hr x⟩

theorem moveRegular_inverse (hL : Function.Injective L) (d : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Function.LeftInverse (moveRegular hL d hr hs) (moveRegular hL d hs hr) := by
  intro a
  obtain ⟨ht,hb,_⟩ := moveRegular_spec hL d hs hr a
  have h₁ := ht.reverse
  have h₂ := (moveRegular_spec hL d hr hs (moveRegular hL d hs hr a)).1
  rw [neg_sub] at h₁
  rw [hb] at h₂
  exact Subtype.ext (h₂.unique hL h₁)

theorem moveRegular_continuous (hL : Function.Injective L) (d : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (moveRegular hL d hs hr) := by
  apply continuous_induced_rng.mpr
  apply continuous_iff_continuousAt.mpr
  intro a
  let S := {x : regularLocus L d s | ∀ i, 0 < balance x.val i ↔ 0 < balance a.val i}
  have hn : S ∈ 𝓝 a := continuous_subtypeVal.continuousAt.preimage_mem_nhds
    (eventually_signs a.property.2.2)
  have hc : ContinuousOn (fun x => (moveRegular hL d hs hr x).val) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_fieldTransport (ℓ := balance a.val) (t := s-r) hL
      (continuous_subtypeVal.comp continuous_subtypeVal)
      (fun y => fieldTransport_signs y.property (moveRegular_spec hL d hs hr y.val).1)
  exact hc.continuousAt hn

/-- Varying the balance gives one map, with continuous inverse.
This assertion is restricted to the regular locus and precedes descent. -/
def regularLocusHomeomorph (hL : Function.Injective L) (d : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    regularLocus L d s ≃ₜ regularLocus L d r where
  toFun := moveRegular hL d hs hr
  invFun := moveRegular hL d hr hs
  left_inv := moveRegular_inverse hL d hs hr
  right_inv := moveRegular_inverse hL d hr hs
  continuous_toFun := moveRegular_continuous hL d hs hr
  continuous_invFun := moveRegular_continuous hL d hr hs

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.CutCompact
public import Cutting.Degeneration.BoundaryLimit
public import Cutting.Degeneration.LimitSurjection

/-!
# The endpoint over varying residual balances

The source contains the whole prescribed set of balances A. A
positive-time transport starts at the identity and satisfies the
normalised gradient equation. We retain its actual values for t > 0
and obtain the endpoint on the whole source at once.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

open Set Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {c : ι → ℂ} {p : Ambient ι κ} {t d : ℝ}
variable {A : Set (ι → ℝ)} {F : ℝ → cutLocus L A d 1 → Ambient ι κ}

/-- Data on the punctured interval. No endpoint data, gradient
estimates, moment preservation or regularity of balances are inputs. -/
structure CutFlow (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d : ℝ)
    (F : ℝ → cutLocus L A d 1 → Ambient ι κ) : Prop where
  start : ∀ x, F 1 x = x.val
  family_mem : ∀ x t, t ∈ Ioc (0 : ℝ) 1 → F t x ∈ family L
  parameter : ∀ x t, t ∈ Ioc (0 : ℝ) 1 → (F t x).1 = (t : ℂ)
  derivative : ∀ x t, t ∈ Ioc (0 : ℝ) 1 →
    HasDerivAt (fun u => F u x) (-(familyField L (F t x))) t
  continuous : ContinuousOn (fun z : ℝ × cutLocus L A d 1 => F z.1 z.2) (Ioc 0 1 ×ˢ univ)

namespace CutFlow

variable (H : CutFlow L A d F)
include H

theorem positive : PositiveFlow L d F where
  initial x := by rw [H.start]; exact x.property.1.1.2.2
  mem := H.family_mem
  parameter := H.parameter
  derivative := H.derivative

variable (hL : Function.Injective L) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
include hL haxis hc

theorem extension : ContinuousExtension L d F :=
  continuous_extension hL haxis hc H.positive H.continuous

theorem endpoint_level (x : cutLocus L A d 1) :
    endpoint F x ∈ levelAt L (balance x.val) d 0 := by
  have he := (H.extension hL haxis hc).central x
  rwa [H.start] at he

/-- The limiting map between the two full cut levels. -/
def toCentral (x : cutLocus L A d 1) : cutLocus L A d 0 :=
  ⟨endpoint F x, by
    have he := H.endpoint_level hL haxis hc x
    have hb : balance (endpoint F x) = balance x.val := he.1.2.1
    have hm : balance (endpoint F x) ∈ A := hb.symm ▸ x.property.2
    exact ⟨⟨⟨he.1.1,rfl,he.1.2.2⟩,he.2⟩,hm⟩⟩

theorem continuous_toCentral : Continuous (H.toCentral hL haxis hc) :=
  continuous_induced_rng.mpr (H.extension hL haxis hc).continuous

theorem preserves (x : cutLocus L A d 1) :
    balance (H.toCentral hL haxis hc x).val = balance x.val ∧
    coordMoment (H.toCentral hL haxis hc x).val.2.2.2.2 = coordMoment x.val.2.2.2.2 := by
  refine ⟨(H.endpoint_level hL haxis hc x).1.2.1,?_⟩
  have he := (H.extension hL haxis hc).auxiliary x
  rwa [H.start] at he

omit hL haxis hc in
private theorem lift_level {ℓ : ι → ℝ} (hA : ℓ ∈ A) (a : levelAt L ℓ d 1) :
    ∃ x : cutLocus L A d 1, F 1 x = a.val := by
  have ha : a.val ∈ cutLocus L A d 1 := by
    simp only [cutLocus, mem_ofPred_eq, a.property.1.2.1]
    exact ⟨a.property,hA⟩
  exact ⟨⟨a.val,ha⟩,H.start _⟩

/-- Every regular central point is reached by the old inverse flow.
At the outer boundary the parameter line supplies the inverse image. -/
theorem in_range (y : cutLocus L A d 0)
    (hy : RegularLevel (balance y.val) d ∨ realSlack (balance y.val) = d) :
    y ∈ range (H.toCentral hL haxis hc) := by
  let b : levelAt L (balance y.val) d 0 := ⟨y.val,y.property.1⟩
  rcases hy with h | h
  · let a := (regularEndpoint hL h).symm b
    obtain ⟨x,hx⟩ := H.lift_level y.property.2 a
    refine ⟨x,Subtype.ext ?_⟩
    exact (H.positive.agrees hL h x a hx).trans
      (congrArg Subtype.val ((regularEndpoint hL h).apply_symm_apply b))
  · obtain ⟨a,ha⟩ := boundaryPath_surjective h 0 b
    obtain ⟨x,hx⟩ := H.lift_level y.property.2 a
    exact ⟨x,Subtype.ext ((H.positive.endpoint_boundary hL x a hx h).trans ha)⟩

/-- A precise residual density condition sufficient for surjectivity.
It only concerns the central level. -/
theorem onto_of_dense (hA : IsCompact (A ∩ {ℓ | realSlack ℓ ≤ d}))
    (hd : Dense {y : cutLocus L A d 0 |
      RegularLevel (balance y.val) d ∨ realSlack (balance y.val) = d}) :
    Function.Surjective (H.toCentral hL haxis hc) := by
  let _ : CompactSpace (cutLocus L A d 1) :=
    isCompact_iff_compactSpace.mp (cutLocus_compact_of_slack hL hA 1)
  have hclosed := (isCompact_range (H.continuous_toCentral hL haxis hc)).isClosed
  exact fun y => closure_minimal (fun z hz => H.in_range hL haxis hc z hz) hclosed (hd y)

/-- Alternatively it suffices to reach arbitrarily close to the
central point in positive time, with varying initial conditions. -/
theorem mem_range_iff (hA : IsCompact (A ∩ {ℓ | realSlack ℓ ≤ d}))
    (y : cutLocus L A d 0) :
    y ∈ range (H.toCentral hL haxis hc) ↔ Approachable F y.val := by
  let _ : CompactSpace (cutLocus L A d 1) :=
    isCompact_iff_compactSpace.mp (cutLocus_compact_of_slack hL hA 1)
  obtain ⟨R,_,hb⟩ := H.positive.square_root hL haxis hc
  rw [← hb.control.mem_range_endpoint_iff H.continuous]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,congrArg Subtype.val hx⟩, fun ⟨x,hx⟩ => ⟨x,Subtype.ext hx⟩⟩

end CutFlow

end Cutting.Degeneration.Transport

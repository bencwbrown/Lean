module

public import Cutting.Degeneration.RegularSymplectic
public import Cutting.Degeneration.TransportPullback

/-!
# The pullback identity for the existing transport maps

A smooth test map into the level may have arbitrary rank. Composing
with the time map gives a smooth map with the same pulled back two-form.
The conclusion mentions only the given map and the actual transport,
so it is directly usable for smooth local sections of a quotient.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {t s r d : ℝ}

open Filter Topology
variable {S T : Set (Ambient ι κ)}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Evaluate both pullbacks on arbitrary tangent vectors in the
parameter space. No regularity of the parametrisation is required
beyond smoothness at the point in question. -/
def PreservesPullbackAt (e : S ≃ₜ T) (f : E → S) (x : E) : Prop :=
  let p := fun y => (f y).val
  let q := fun y => (e (f y)).val
  ContDiffAt ℝ ∞ q x ∧ ∀ u v : E,
    flatForm ι κ ![fderiv ℝ q x u, fderiv ℝ q x v] =
      flatForm ι κ ![fderiv ℝ p x u, fderiv ℝ p x v]

theorem SymplecticLift.pullback {e : S ≃ₜ T} {F G : Ambient ι κ → Ambient ι κ}
    {f : E → S} (h : SymplecticLift L ℓ t e (f x) F G) (hL : Function.Injective L)
    (hf : ContDiffAt ℝ ∞ (fun y => (f y).val) x)
    (hm : ∀ᶠ y in 𝓝 x, (f y).val ∈ family L)
    (hc : ∀ᶠ y in 𝓝 x, (f y).val.1 = (f x).val.1) :
    PreservesPullbackAt e f x := by
  have ha : ContinuousAt f x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hf.continuousAt
  refine h.forward.pullback (f := fun y => (f y).val) (g := fun y => (e (f y)).val)
    hL hf ?_ hm hc
  exact (ha.eventually h.agrees).mono fun _ he => he.symm

/-- Preservation along any smoothly parametrised piece of a regular
level, with s and r allowed in either order. -/
theorem regularTransport_pullback (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (f : E → levelAt L ℓ d s) (hf : ContDiffAt ℝ ∞ (fun y => (f y).val) x) :
    PreservesPullbackAt (regularTransportHomeomorph hL h hs hr) f x := by
  obtain ⟨_,_,he⟩ := regularTransport_symplectic hL h hs hr (f x)
  exact he.pullback hL hf (Eventually.of_forall fun y => (f y).property.1.1)
    (Eventually.of_forall fun y =>
    (f y).property.2.trans (f x).property.2.symm)

theorem regularEndpoint_pullback (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (f : E → levelAt L ℓ d 1) (hf : ContDiffAt ℝ ∞ (fun y => (f y).val) x) :
    PreservesPullbackAt (regularEndpoint hL h) f x :=
  regularTransport_pullback hL h ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ f hf

/-- The test map may vary the residual balance as well. -/
theorem regularLocus_pullback (hL : Function.Injective L) (d : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (f : E → regularLocus L d s) (hf : ContDiffAt ℝ ∞ (fun y => (f y).val) x) :
    PreservesPullbackAt (regularLocusHomeomorph hL d hs hr) f x := by
  obtain ⟨_,_,he⟩ := regularLocus_symplectic hL d hs hr (f x)
  exact he.pullback hL hf (Eventually.of_forall fun y => (f y).property.1.1.1)
    (Eventually.of_forall fun y =>
    (f y).property.1.2.trans (f x).property.1.2.symm)

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.FieldComposition
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen

/-!
# Extending a local property to every pair of times on a trajectory

A local property of short transports can be propagated along the time
interval if it is stable under composition. For the reverse step we need
a single time bound that works for all nearby initial conditions.
-/

@[expose] public noncomputable section

open Filter Topology Set Metric

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)}

/-- A property stable under composition and valid on sufficiently short steps
in either direction holds on every segment of a solution. -/
theorem propagate_steps (hL : Function.Injective L) (ℓ : ι → ℝ)
    (A : ℝ → Model ι κ → Model ι κ → Prop)
    (htrans : ∀ {r s x y z}, A r x y → A s y z → A (r + s) x z)
    (hlocal : ∀ x ∈ domain ι κ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ y in 𝓝 x, ∀ t ∈ Ioo (-c) c, ∃ z, A t y z ∧ z ∈ domain ι κ ∧
        FieldTransport L ℓ t (writeChart L ℓ y) (writeChart L ℓ z))
    {D : Set ℝ} {p : ℝ → Model ι κ} (ho : IsOpen D) (hs : Convex ℝ D)
    (hm : Set.MapsTo p D (domain ι κ)) (hd : ∀ t ∈ D, HasDerivAt p (gradientHamiltonian L ℓ (p t)) t)
    {r s : ℝ} (hr : r ∈ D) (hs' : s ∈ D) : A (s - r) (p r) (p s) := by
  obtain ⟨R, hR⟩ := decoder_exists hL
  have step {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D)
      (h : ∃ z, A (b - a) (p a) z ∧ z ∈ domain ι κ ∧
        FieldTransport L ℓ (b - a) (writeChart L ℓ (p a)) (writeChart L ℓ z)) :
      A (b - a) (p a) (p b) := by
    obtain ⟨z, hz, hmz, ht⟩ := h
    have hwrite := ht.unique hL (fieldTransport_between ho hs hm hd ha hb)
    have he : z = p b := by
      rw [← read_write hR ℓ hmz, ← read_write hR ℓ (hm hb), hwrite]
    exact he ▸ hz
  refine hs.isPreconnected.induction₂' (fun a b => A (b - a) (p a) (p b)) ?_ ?_ hr hs'
  · intro a ha
    obtain ⟨c, hc, hx⟩ := hlocal (p a) (hm ha)
    have hnear := (hd a ha).continuousAt.eventually hx
    filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hc)] with b hb hy hdist
    have hf : b - a ∈ Ioo (-c) c := abs_lt.mp (by rwa [← Real.dist_eq])
    have hg : a - b ∈ Ioo (-c) c := abs_lt.mp (by rwa [← Real.dist_eq, dist_comm])
    exact ⟨step ha hb (hx.self_of_nhds _ hf), step hb ha (hy _ hg)⟩
  · intro a b c _ _ _ hab hbc
    simpa only [add_comm (b - a), sub_add_sub_cancel] using htrans hab hbc

end Cutting.Degeneration.Transport

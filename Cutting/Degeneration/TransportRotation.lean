module

public import Cutting.Degeneration.RegularTransport

/-!
# Equivariance of transport on every regular joint level

The defining equations on the ambient space are invariant under
rotation, even on a wall. On the regular locus the rotated trajectory
is the unique trajectory from the rotated starting point.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s t : ℝ}
  {r : ι → ℂ} {c e : ℂ} {a : Ambient ι κ}

private theorem phase_moment {w : ℂ} (hw : Complex.normSq w = 1) (z : ℂ) :
    coordMoment (w * z) = coordMoment z := by
  rw [coordMoment, map_mul, hw, one_mul, coordMoment]

/-- The rotations preserve both family equations and all real moment
constraints in every fibre. -/
theorem rotateAmbient_mem_levelAt (hr : ∀ i, Complex.normSq (r i) = 1)
    (hc : Complex.normSq c = 1) (he : Complex.normSq e = 1)
    (ha : a ∈ levelAt L ℓ d s) : rotateAmbient κ r c e a ∈ levelAt L ℓ d s := by
  obtain ⟨⟨⟨b, hp, hv⟩, hm, hd⟩, ht⟩ := ha
  have hw (i : ι) : Complex.normSq (c / r i) = 1 := by
    rw [Complex.normSq_div, hc, hr, div_one]
  refine ⟨⟨⟨c • b, ?_, ?_⟩, ?_, ?_⟩, ht⟩
  · rw [map_smul, ← hp]
    funext i
    have hn : r i ≠ 0 := fun hz => one_ne_zero ((hr i).symm.trans (Complex.normSq_eq_zero.mpr hz))
    change r i * a.2.1 i * (c / r i * a.2.2.1 i) = c * (a.2.1 i * a.2.2.1 i)
    rw [mul_mul_mul_comm, mul_div_cancel₀ _ hn]
  · change (1 - a.1) • (c • b.2) = a.1 • (c • a.2.2.2.1)
    rw [smul_comm (1 - a.1), hv, smul_comm c]
  · rw [← hm]
    funext i
    change coordMoment (r i * a.2.1 i) - coordMoment (c / r i * a.2.2.1 i) =
      coordMoment (a.2.1 i) - coordMoment (a.2.2.1 i)
    rw [phase_moment (hr i), phase_moment (hw i)]
  · change (∑ i, coordMoment (c / r i * a.2.2.1 i)) + coordMoment (e * a.2.2.2.2) +
      (∑ j, coordMoment (c * a.2.2.2.1 j)) = d
    simp only [phase_moment (hw _), phase_moment he, phase_moment hc]
    exact hd

def rotateLevel (hr : ∀ i, Complex.normSq (r i) = 1) (hc : Complex.normSq c = 1)
    (he : Complex.normSq e = 1) (a : levelAt L ℓ d s) : levelAt L ℓ d s :=
  ⟨rotateAmbient κ r c e a.val, rotateAmbient_mem_levelAt hr hc he a.property⟩

/-- The same rotations act before and after transport, including in
the inverse map from the central level. -/
theorem regularTransport_rotate (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ i, Complex.normSq (r i) = 1) (hc : Complex.normSq c = 1)
    (he : Complex.normSq e = 1) (a : levelAt L ℓ d s) :
    regularTransport hL h hs ht (rotateLevel hr hc he a) =
      rotateLevel hr hc he (regularTransport hL h hs ht a) :=
  Subtype.ext ((moveLevel_spec hL h hs ht (rotateLevel hr hc he a)).unique hL
    ((moveLevel_spec hL h hs ht a).rotate hL hr hc he))

end Cutting.Degeneration.Transport

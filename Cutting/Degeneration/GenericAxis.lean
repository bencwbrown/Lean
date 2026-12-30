module

public import Cutting.Degeneration.AffineBalances
public import Cutting.Degeneration.TransportFamily
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Choosing the axis of the degeneration

The normals are all nonzero, so a real vector avoids their kernels
simultaneously. We use it as the first vector of complex coordinates.
This supplies both the distinguished axis and a complementary space,
including when the rank is one and the complement is zero.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] {n : ℕ}

private theorem axis_coordinates (hdim : Fintype.card σ = n + 1)
    (v : σ → ℂ) (hv : v ≠ 0) :
    ∃ e : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n), e v = (1, 0) := by
  let e : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n) := LinearEquiv.ofFinrankEq _ _ (by
    simpa [Axis, Module.finrank_prod, Module.finrank_pi, add_comm] using hdim)
  let a := LinearEquiv.toSpanNonzeroSingleton ℂ _ (e v) (by simpa using hv)
  let b := LinearEquiv.toSpanNonzeroSingleton ℂ _ ((1, 0) : Axis (Fin n)) (by simp)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  refine ⟨e.trans g, ?_⟩
  have h := hg (a 1)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  simpa [a, b] using h.symm

/-- Choose the axis and the complexified normal map together, so the
restriction to the original real vector space is the given map. -/
theorem generic_axis [Nonempty ι] (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (W : σ → ι → ℤ) (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
    (hnormal : ∀ i, ∃ v, U v i ≠ 0) (hdim : Fintype.card σ = n + 1) :
    ∃ (L : Axis (Fin n) →L[ℂ] (ι → ℂ)) (e : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n)),
      (∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (U v i : ℂ)) ∧
      (∀ i, L (1, 0) i ≠ 0) := by
  obtain ⟨_, ⟨x, rfl⟩, _, hx⟩ := affineBalances_regular U 0 zero_lt_one
    ⟨0, by simp⟩ hnormal
  have hx' (i : ι) : U x i ≠ 0 := by simpa using hx i
  let B : (σ → ℂ) →ₗ[ℂ] (ι → ℂ) := LinearMap.pi fun i =>
    ∑ j, (W j i : ℂ) • LinearMap.proj j
  have hB (v : σ → ℝ) (i : ι) : B (fun j => (v j : ℂ)) i = (U v i : ℂ) := by
    simp [B, LinearMap.sum_apply, hw, mul_comm]
  have h0 : (fun j => (x j : ℂ)) ≠ 0 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi := hB x i
    rw [h, map_zero, Pi.zero_apply] at hi
    exact hx' i (Complex.ofReal_injective hi.symm)
  obtain ⟨e, he⟩ := axis_coordinates hdim _ h0
  let L := (B.comp e.symm.toLinearMap).toContinuousLinearMap
  have hL (v : σ → ℝ) (i : ι) : L (e (fun j => (v j : ℂ))) i = (U v i : ℂ) := by
    simpa [L] using hB v i
  refine ⟨L, e, hL, fun i => ?_⟩
  rw [← he, hL]
  exact Complex.ofReal_ne_zero.mpr (hx' i)

end Cutting.Degeneration.Transport

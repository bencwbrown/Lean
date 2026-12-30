module

public import Cutting.Hypertoric.WeightSpace

/-!
# Residual weights in the dual lattice sequence (Part II, §6.1)

In the notation of (36), π and iota are the maps on dual lattices.
After subtracting the fixed lift λ, the exponent difference of every
semi-invariant monomial belongs to the image of π.
-/

@[expose] public section

namespace Cutting.Hypertoric

open MvPolynomial

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Exactness supplies a residual weight, and injectivity makes it unique. -/
theorem existsUnique_residualWeight_iff
    (π : X →+ (ι → ℤ)) (iota : (ι → ℤ) →+ Y)
    (hπ : Function.Injective π) (hex : π.range = iota.ker)
    (lam : ι → ℤ) (m : (ι ⊕ ι) →₀ ℕ) :
    (∃! x, difference m = lam + π x) ↔ iota (difference m) = iota lam := by
  have hker : iota (difference m) = iota lam ↔ difference m - lam ∈ π.range := by
    rw [hex, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  rw [hker, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨x, hx, _⟩
    exact ⟨x, by rw [hx, add_sub_cancel_left]⟩
  · rintro ⟨x, hx⟩
    have hx' : difference m = lam + π x := by rw [hx, add_sub_cancel]
    refine ⟨x, hx', ?_⟩
    intro y hy
    exact hπ (add_left_cancel (hy.symm.trans hx'))

/-- Group the semi-invariant monomials by residual weight, retaining the
same upper bound on their fibre-rotation degree. -/
theorem filteredSemiInvariant_eq_iSup [Fintype ι] (K : Type*) [Field K]
    (π : X →+ (ι → ℤ)) (iota : (ι → ℤ) →+ Y)
    (hπ : Function.Injective π) (hex : π.range = iota.ker)
    (lam : ι → ℤ) (d : ℕ) :
    restrictSupport K {m : (ι ⊕ ι) →₀ ℕ |
      iota (difference m) = iota lam ∧ rotationDegree m ≤ d} =
    ⨆ x : X, restrictSupport K {m | difference m = lam + π x ∧ rotationDegree m ≤ d} := by
  have hs : {m : (ι ⊕ ι) →₀ ℕ | iota (difference m) = iota lam ∧ rotationDegree m ≤ d} =
      ⋃ x : X, {m | difference m = lam + π x ∧ rotationDegree m ≤ d} := by
    ext m
    rw [Set.mem_iUnion]
    have h := existsUnique_residualWeight_iff π iota hπ hex lam m
    constructor
    · rintro ⟨hm, hd⟩
      obtain ⟨x, hx, _⟩ := h.mpr hm
      exact ⟨x, hx, hd⟩
    · rintro ⟨x, hx, hd⟩
      refine ⟨h.mp ⟨x, hx, ?_⟩, hd⟩
      intro y hy
      exact hπ (add_left_cancel (hy.symm.trans hx))
  simp only [hs, restrictSupport_eq_span, Set.image_iUnion, Submodule.span_iUnion]

end Cutting.Hypertoric

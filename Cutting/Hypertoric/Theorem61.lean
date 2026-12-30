module

public import Cutting.Hypertoric.ResidualWeights

/-!
# Part II, Theorem 6.1 in polynomial semi-invariants

For each d we start with the image of the reducing-character monomials of
w-degree at most d in P / JP. The lattice maps are the maps π* and ι* of
(36). The rows g are the linear equations of the moment map in h-coordinates.

The geometric input is kept separate. Proposition 5.1 identifies the
semi-invariants with sections, compatibly with residual weights and the
filtration. For the positive regular cut one also needs Theorem 5.6(i).
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

variable {ι X V : Type*} [Fintype ι]

/-- A sign region truncated by its own affine cutting inequality, as in Part I. -/
def truncatedRegion (L : V → ι → ℝ) (δ : ℝ) (A : Finset ι) : Set V :=
  {p | (∀ i ∈ A, L p i ≤ 0) ∧ (∀ i ∉ A, 0 ≤ L p i) ∧ -(∑ i ∈ A, L p i) ≤ δ}

/-- The set-theoretic support calculation of Part I, Proposition 4.6. No
regularity is needed for this equality of sets of solutions to inequalities. -/
theorem union_truncatedRegion (L : V → ι → ℝ) (δ : ℝ) :
    (⋃ A, truncatedRegion L δ A) = {p | realSlack (L p) ≤ δ} := by
  classical
  ext p
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨A, hin, hout, h⟩
    change realSlack (L p) ≤ δ
    rwa [realSlack_on_region (L p) A hin hout]
  · intro h
    let A := Finset.univ.filter (fun i => L p i ≤ 0)
    have hin : ∀ i ∈ A, L p i ≤ 0 := fun i hi => (Finset.mem_filter.mp hi).2
    have hout : ∀ i ∉ A, 0 ≤ L p i := by
      intro i hi
      exact le_of_not_ge (fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    refine ⟨A, hin, hout, ?_⟩
    rw [← realSlack_on_region (L p) A hin hout]
    exact h

theorem lattice_support (ℓ : X → ι → ℤ) (lift : X → V) (L : V → ι → ℝ)
    (hℓ : ∀ x i, (ℓ x i : ℝ) = L (lift x) i) (d : ℕ) :
    {x | slack (ℓ x) ≤ d} = lift ⁻¹' (⋃ A, truncatedRegion L d A) := by
  rw [union_truncatedRegion]
  ext x
  change slack (ℓ x) ≤ d ↔ realSlack (L (lift x)) ≤ (d : ℝ)
  rw [← show (fun i => (ℓ x i : ℝ)) = L (lift x) from funext (hℓ x), ← cast_slack]
  exact Nat.cast_le.symm

variable {K ρ Y κ : Type*} [Field K] [Fintype ρ] [AddCommGroup X] [AddCommGroup Y]

/-- The filtered polynomial statement of Theorem 6.1. The first two hypotheses
on the lattice maps supply residual labels. Surjectivity in the h-coordinates
and N = r + n determine the number of generators. The bounded nonempty base
region is used only for finiteness of the sum. -/
theorem residualWeightMultiplicities
    (π : X →+ (ι → ℤ)) (iota : (ι → ℤ) →+ Y)
    (hπ : Function.Injective π) (hex : π.range = iota.ker)
    (lam : ι → ℤ) (g : ρ → ι →₀ K) (hsurj : Function.Surjective (momentLinearMap g))
    (n : ℕ) (hdim : Fintype.card ι = Fintype.card ρ + n)
    (lift : X → κ → ℝ) (hinj : Function.Injective lift)
    (A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (c : ι → ℝ)
    (hℓ : ∀ x i, ((lam + π x) i : ℝ) = A (lift x) i + c i)
    (hne : ∃ p, ∀ i, 0 ≤ A p i + c i)
    (hbox : ∃ B : ℝ, ∀ p, (∀ i, 0 ≤ A p i + c i) → ∀ j, |p j| ≤ B)
    (d : ℕ) :
    let F := filteredSemiInvariant (momentIdeal g) iota lam d
    let W := fun x => filteredWeight (momentIdeal g) (lam + π x) d
    let S := fun x => slack (lam + π x)
    ∃ hs : {x | S x ≤ d}.Finite,
      (∀ x, Module.finrank K (W x) = if S x ≤ d then (d - S x + n).choose n else 0) ∧
      Function.support (fun x => Module.finrank K (W x)) = {x | S x ≤ d} ∧
      {x | S x ≤ d} = lift ⁻¹' (⋃ B, truncatedRegion (fun p => A p + c) d B) ∧
      Nonempty (F ≃ₗ[K] ((x : ↥hs.toFinset) → ↥(W x.val))) ∧
      FiniteDimensional K F ∧
      Module.finrank K F = ∑ x ∈ hs.toFinset, (d - S x + n).choose n := by
  have hg := independent_of_moment_surjective hsurj
  have h := incomparable_of_bounded_region (fun x => lam + π x) lift hinj A c hℓ hne hbox
  have hs := finite_slack_sublevel (fun x => lam + π x) h d
  exact ⟨hs, fun x => finrank_filteredWeight hg hdim (lam + π x) d,
    support_filteredWeight π lam d hg hdim,
    lattice_support (fun x => lam + π x) lift (fun p => A p + c) hℓ d,
    ⟨residualDecomposition π iota hπ hex lam d (momentIdeal g) hs⟩,
    finiteDimensional_filteredSemiInvariant π iota hπ hex lam d hg hdim hs,
    finrank_filteredSemiInvariant π iota hπ hex lam d hg hdim hs⟩

end Cutting.Hypertoric

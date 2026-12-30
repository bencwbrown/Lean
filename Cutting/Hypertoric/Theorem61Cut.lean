module

public import Cutting.Hypertoric.CutDecomposition

/-!
# Part II, Theorem 6.1 on the cut

The single-weight results in `CutBasis` work without boundedness. Here the
nonempty bounded base region makes the support finite. On the quotient
presentation the basis vectors are restrictions of the homogenised
polynomials, in the frame 1_d. The proof uses the algebraic comparison for
H⁰ at every natural level, in particular at the positive regular levels.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

variable {ι ρ X K V κ : Type*} [Fintype ι] [Fintype ρ] [AddCommGroup X]
  [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Equation (39) and the multiplicity, support and dimension statements of
Theorem 6.1 for sections on the cut. Bijectivity of addition means that
each section is a unique sum of the indicated eigensections. -/
theorem cutWeightMultiplicities
    (π : X →+ (ι → ℤ)) (iota : (ι → ℤ) →+ (ρ → ℤ))
    (hπ : Function.Injective π) (hex : π.range = iota.ker)
    (lam : ι → ℤ) (g : ρ → ι →₀ K) (hsurj : Function.Surjective (momentLinearMap g))
    (n : ℕ) (hdim : Fintype.card ι = Fintype.card ρ + n)
    (u : ι → V) (hrel : ∀ j, Finsupp.linearCombination K u (g j) = 0) (hu : ∀ i, u i ≠ 0)
    (lift : X → κ → ℝ) (hinj : Function.Injective lift)
    (A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (c : ι → ℝ)
    (hℓ : ∀ x i, ((lam + π x) i : ℝ) = A (lift x) i + c i)
    (hne : ∃ p, ∀ i, 0 ≤ A p i + c i)
    (hbox : ∃ B : ℝ, ∀ p, (∀ i, 0 ≤ A p i + c i) → ∀ j, |p j| ≤ B)
    (d : ℕ) :
    let J := momentIdeal g
    let U := semistableOpen J iota lam
    let hg := independent_of_moment_surjective hsurj
    let W := cutResidualWeight g iota lam d π
    let S := fun x => slack (lam + π x)
    ∃ (hs : {x | S x ≤ d}.Finite) (b : ∀ x, Module.Basis (BasisIndex n (S x) d) K (W x)),
      (∀ x t, (b x t).val.val = cutRestrict J iota lam d
        (cylinderPull U (restrictFibre J iota lam (chartMonomial J (lam + π x) *
          ∏ i : Fin n, qClass hg hdim i ^ t.val i.succ)) * auxiliaryY g iota lam ^ t.val 0)) ∧
      (∀ x t (a : Kˣ), residualRotationCutPull g iota lam d a (b x t).val.val =
        ((a : K) ^ (d - t.val 0)) • (b x t).val.val) ∧
      (∀ x, Module.finrank K (W x) = if S x ≤ d then (d - S x + n).choose n else 0) ∧
      Function.support (fun x => Module.finrank K (W x)) = {x | S x ≤ d} ∧
      {x | S x ≤ d} = lift ⁻¹' (⋃ B, truncatedRegion (fun p => A p + c) d B) ∧
      Function.Bijective (combineWeights W hs) ∧
      FiniteDimensional K (cutSections g iota lam d 1) ∧
      Module.finrank K (cutSections g iota lam d 1) =
        ∑ x ∈ hs.toFinset, (d - S x + n).choose n := by
  have hg := independent_of_moment_surjective hsurj
  have hp := extended_momentIdeal_isPrime hg hdim (X_notMem_momentIdeal_of_normals u hrel hu)
  have hsep := separatesWeights_pi K ρ
  obtain ⟨hs, _, _, hregions, _, _, _⟩ :=
    residualWeightMultiplicities π iota hπ hex lam g hsurj n hdim lift hinj A c hℓ hne hbox d
  exact ⟨hs, cutResidualBasis g iota lam d π hg hdim hsep hex,
    cutResidualBasis_apply g iota lam d π hg hdim hsep hex,
    cutResidualBasis_rotation g iota lam d π hg hdim hsep hex,
    finrank_cutResidualWeight g iota lam d π hg hdim hsep hex,
    support_cutResidualWeight g iota lam d π hg hdim hsep hex, hregions,
    combineCutWeights_bijective g iota lam d π hg hdim hsep hex hπ hs,
    finiteDimensional_cutSections g iota lam d π hg hdim hsep hex hπ hs,
    finrank_cutSections_sum g iota lam d π hg hdim hsep hex hπ hs⟩

end Cutting.Hypertoric

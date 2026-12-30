module

public import Cutting.Hypertoric.ResidualProduct
public import Cutting.Hypertoric.RotationFiltration
public import Cutting.Hypertoric.ReducedFibre

/-!
# Part II, Lemma 5.5 — Invariant sections

The source is the sum of rotation eigenspaces of weight i ≤ d in the
quotient presentation. The target is the fixed subspace on the entire
product with the affine line. It uses the pullback action in the frame 1_d.
The comparison with sections on the cut belongs to Theorem 5.6(i).
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

section Lemma

variable {ι ρ K V : Type*} [Fintype ι] [Fintype ρ] [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] (g : ρ → ι →₀ K)
  (iota : (ι → ℤ) →+ (ρ → ℤ)) (lam : ι → ℤ)

local notation "J" => momentIdeal g
local notation "U" => semistableOpen (momentIdeal g) iota lam
local notation "rot" => fun c => AlgHom.toLinearMap (rotationOpenPull iota lam g c)

/-- The equivariant isomorphism of Lemma 5.5, its value on each weight
space and its inverse. The moment data supply primeness as in Proposition 5.1.
The last clause gives both stability of the filtration and equivariance
for every lift of the residual point. Independence of the lift is proved
by `ambientOpenPull_congr` and `ambientProductPull_congr`. -/
theorem lemma55 (u : ι → V) (hsurj : Function.Surjective (momentLinearMap g))
    {n : ℕ} (hdim : Fintype.card ι = Fintype.card ρ + n)
    (hrel : ∀ j, Finsupp.linearCombination K u (g j) = 0) (hu : ∀ i, u i ≠ 0)
    (d : ℕ) :
    ∃ e : filteredSections g iota lam 1 d ≃ₗ[K] invariantSections g iota lam 1 d,
      (∀ (i : ℤ) (x : Regular U) (hi : i ≤ (d : ℤ))
          (hx : x ∈ rotationSpace (descentSections J iota lam 1) (rot) i),
        (e ⟨x, mem_cutFiltration_of_weight _ _ _ hi hx⟩).val =
          cylinderPull U x * auxiliaryY g iota lam ^ ((d : ℤ) - i).toNat) ∧
      (∀ s, (e.symm s).val = cylinderEval U 1 s.val) ∧
      (∀ t (x : filteredSections g iota lam 1 d),
        ∃ y : filteredSections g iota lam 1 d,
          y.val = ambientOpenPull J iota lam 1 t x ∧
          (e y).val = ambientProductPull J iota lam 1 t (e x).val) := by
  have hp := extended_momentIdeal_isPrime (independent_of_moment_surjective hsurj)
    hdim (X_notMem_momentIdeal_of_normals u hrel hu)
  have hsep := separatesWeights_pi K ρ
  refine ⟨cutSectionEquiv g iota lam 1 d, ?_, cutSectionEquiv_inverse g iota lam 1 d, ?_⟩
  · exact fun _ _ hi hx => cutSectionEquiv_weight g iota lam 1 d hi hx
  · intro t x
    exact ⟨⟨_, ambientOpenPull_filtered g iota lam hsep 1 d t x.property⟩, rfl,
      cutSectionEquiv_ambient g iota lam hsep 1 d t x⟩

end Lemma

/-- The filtered polynomial computation of §6 now counts the fixed sections
on the product, in any common tensor degree. -/
theorem finrank_invariantSections {ι ρ K Y : Type*} [Fintype ι] [Field K] [CharZero K]
    [AddCommGroup Y] (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)
    [(extendedIdeal (momentIdeal g)).IsPrime] (hsep : SeparatesWeights K Y) (m d : ℕ) :
    Module.finrank K (invariantSections g iota lam m (m * d)) =
      Module.finrank K (filteredSemiInvariant (momentIdeal g) iota (m • lam) (m * d)) :=
  (tensorCutEquiv g iota lam m d).finrank_eq.symm.trans
    (finrank_cutFiltration g iota lam hsep m (m * d))

end Cutting.Hypertoric

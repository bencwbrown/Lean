module

public import Cutting.Hypertoric.CutBasis
public import Cutting.Hypertoric.TransportWeights
public import Cutting.Hypertoric.Theorem61

/-!
# The finite residual decomposition on the cut

Summing the actual eigensections gives the inverse of the decomposition.
This also assembles the bases in (39) into one basis indexed by the
residual weight and the tuple of exponents above it.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Multiplicative

variable {ι K Y ρ X : Type*} [Fintype ι] [Field K] [AddCommGroup Y] [AddCommGroup X]
  (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d : ℕ)
  (π : X →+ (ι → ℤ))

local notation "J" => momentIdeal g
local notation "F" => filteredSemiInvariant (momentIdeal g) iota lam d
local notation "C" => cutSections g iota lam d 1
local notation "P" => fun x => filteredWeight (momentIdeal g) (lam + π x) d
local notation "W" => cutResidualWeight g iota lam d π

variable [Fintype ρ] [CharZero K] [(extendedIdeal (momentIdeal g)).IsPrime]
  {n : ℕ} (hg : LinearIndependent K g) (hdim : Fintype.card ι = Fintype.card ρ + n)
  (hsep : SeparatesWeights K Y) (hex : π.range = iota.ker)

local notation "e" => cutWeightEquiv g iota lam d π hg hdim hsep hex
local notation "B" => cutResidualBasis g iota lam d π hg hdim hsep hex

include hg hdim hsep hex in
theorem support_cutResidualWeight :
    Function.support (fun x => Module.finrank K (W x)) = {x | slack (lam + π x) ≤ d} := by
  ext x
  change Module.finrank K (W x) ≠ 0 ↔ slack (lam + π x) ≤ d
  let _ := finiteDimensional_cutResidualWeight g iota lam d π hg hdim hsep hex x
  rw [Ne, Submodule.finrank_eq_zero,
    cutResidualWeight_eq_bot_iff g iota lam d π hg hdim hsep hex, not_lt]

variable (hπ : Function.Injective π) (hs : {x | slack (lam + π x) ≤ d}.Finite)

include hπ hg hdim hsep hex in
/-- Every cut section is a unique sum of its residual weight components. -/
theorem combineCutWeights_bijective : Function.Bijective (combineWeights (W) hs) :=
  combineWeights_bijective π iota hπ hex lam d J hs (W)
    (polynomialCutEquiv g iota lam d hg hdim hsep) (e)
    (cutWeightEquiv_apply g iota lam d π hg hdim hsep hex)

local notation "bij" => combineCutWeights_bijective g iota lam d π hg hdim hsep hex hπ hs

/-- A product over the finite support represents the direct sum. -/
def cutResidualDecomposition :
    C ≃ₗ[K] ((x : ↥hs.toFinset) → ↥(W x.val)) :=
  (LinearEquiv.ofBijective (combineWeights (W) hs) (bij)).symm

theorem cutResidualDecomposition_symm_apply (v : (x : ↥hs.toFinset) → ↥(W x.val)) :
    (cutResidualDecomposition g iota lam d π hg hdim hsep hex hπ hs).symm v =
      ∑ x, (v x).val :=
  combineWeights_apply (W) hs v

/-- One basis for all cut sections, with the weight label retained. -/
def cutSectionsBasis :
    Module.Basis (Σ x : ↥hs.toFinset, BasisIndex n (slack (lam + π x.val)) d) K C :=
  combinedWeightBasis (W) hs (bij)
    (ι := fun x => BasisIndex n (slack (lam + π x.val)) d) (fun x => B x.val)

local notation "b" => cutSectionsBasis g iota lam d π hg hdim hsep hex hπ hs

theorem cutSectionsBasis_apply (x : ↥hs.toFinset) (t : BasisIndex n (slack (lam + π x.val)) d) :
    b ⟨x, t⟩ = (B x.val t).val :=
  combinedWeightBasis_apply (W) hs (bij)
    (ι := fun x => BasisIndex n (slack (lam + π x.val)) d) (fun x => B x.val) x t

/-- The character on each basis vector is evaluated on the ambient lift. -/
theorem cutSectionsBasis_ambient (x : ↥hs.toFinset) (t : BasisIndex n (slack (lam + π x.val)) d)
    (a : Multiplicative (ι → ℤ) →* Kˣ) :
    ambientCutPull g iota lam d a (b ⟨x, t⟩).val = (a (ofAdd (π x.val)) : K) • (b ⟨x, t⟩).val := by
  rw [cutSectionsBasis_apply]
  exact (B x.val t).property a

include hg hdim hsep hex hπ hs in
theorem finiteDimensional_cutSections : FiniteDimensional K C := by
  let _ := finiteDimensional_filteredSemiInvariant π iota hπ hex lam d hg hdim hs
  exact (polynomialCutEquiv g iota lam d hg hdim hsep).finiteDimensional

include hg hdim hsep hex hπ in
theorem finrank_cutSections_sum :
    Module.finrank K C = ∑ x ∈ hs.toFinset, (d - slack (lam + π x) + n).choose n :=
  (finrank_cutSections g iota lam hg hdim hsep d).trans
    (finrank_filteredSemiInvariant π iota hπ hex lam d hg hdim hs)

end Cutting.Hypertoric

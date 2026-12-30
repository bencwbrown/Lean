module

public import Cutting.Hypertoric.CutWeights
public import Cutting.Hypertoric.BasisRotation

/-!
# The individual bases of Part II, equation (39), on the cut

The first index of t records the exponent of y. The remaining indices
record the powers of the complementary forms qᵢ in the moment variables.
Only those powers and the minimal monomial contribute to residual rotation.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

theorem dropY_degree_add_y {n S d : ℕ} (t : BasisIndex n S d) :
    S + (dropY n S d t).val.degree + t.val 0 = d := by
  have h := t.property
  rw [Fin.sum_univ_succ] at h
  rw [Finsupp.degree_eq_sum]
  change S + (∑ i : Fin n, t.val i.succ) + t.val 0 = d
  omega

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
local notation "U" => semistableOpen (momentIdeal g) iota lam
local notation "res" => restrictFibre (momentIdeal g) iota lam
local notation "rot" => fun c => AlgHom.toLinearMap (rotationOpenPull iota lam g c)
local notation "Ψ" => psiD g iota lam d hg hdim hsep

/-- Homogenisation on a polynomial rotation eigenvector leaves precisely j
degrees for y. -/
theorem polynomialCutEquiv_weight (p : F) (w j : ℕ) (hw : w + j = d)
    (hp : ∀ c : Kˣ, rotationPull g c p.val = ((c : K) ^ w) • p.val) :
    (polynomialCutEquiv g iota lam d hg hdim hsep p).val =
      cutRestrict J iota lam d (cylinderPull U (res p.val) * auxiliaryY g iota lam ^ j) := by
  have hle : filteredSections g iota lam 1 d ≤ descentSections J iota lam 1 := by
    unfold filteredSections cutFiltration
    exact iSup_le fun _ => iSup_le fun _ => fun _ h => h.1
  have hx : res p.val ∈ rotationSpace (descentSections J iota lam 1) (rot) (w : ℤ) := by
    refine ⟨hle (filteredRestriction g iota lam d hsep p).property, fun c => ?_⟩
    change rotationOpenPull iota lam g c (res p.val) = _
    rw [rotationOpenPull_restrict, hp, map_smul, zpow_natCast]
  have h := psiD_weight g iota lam d hg hdim hsep (i := w) (by omega) hx
  rw [show ((d : ℤ) - w).toNat = j by omega] at h
  exact h

/-- The residual action rotates the original fibre and fixes the auxiliary coordinate. -/
theorem polynomialCutEquiv_rotation (p : F) (w : ℕ) (c : Kˣ)
    (hp : rotationPull g c p.val = ((c : K) ^ w) • p.val) :
    residualRotationCutPull g iota lam d c (polynomialCutEquiv g iota lam d hg hdim hsep p).val =
      ((c : K) ^ w) • (polynomialCutEquiv g iota lam d hg hdim hsep p).val := by
  let s := filteredRestriction g iota lam d hsep p
  change residualRotationCutPull g iota lam d c (Ψ s).val = _ • (Ψ s).val
  rw [← psiD_rotation g iota lam d hg hdim hsep, ← Submodule.coe_smul_of_tower,
    ← map_smul (Ψ), Subtype.val_inj, (Ψ).injective.eq_iff]
  apply Subtype.ext
  change rotationOpenPull iota lam g c (res p.val) = ((c : K) ^ w) • res p.val
  rw [rotationOpenPull_restrict, hp, map_smul]

/-- A basis of the actual residual character space of cut sections. -/
def cutResidualBasis (x : X) :
    Module.Basis (BasisIndex n (slack (lam + π x)) d) K (W x) :=
  (residualBasis hg hdim (lam + π x) d).map (e x)

local notation "B" => cutResidualBasis g iota lam d π hg hdim hsep hex

theorem cutResidualBasis_apply (x : X) (t : BasisIndex n (slack (lam + π x)) d) :
    (B x t).val.val = cutRestrict J iota lam d
      (cylinderPull U (res (chartMonomial J (lam + π x) *
        ∏ i : Fin n, qClass hg hdim i ^ t.val i.succ)) * auxiliaryY g iota lam ^ t.val 0) := by
  let p := residualBasis hg hdim (lam + π x) d t
  let q := includeWeight g iota lam d π hex x p
  have h := polynomialCutEquiv_weight g iota lam d hg hdim hsep q _ _ (dropY_degree_add_y t)
    (rotationPull_residualBasis hg hdim (lam + π x) d t)
  rw [cutResidualBasis, Module.Basis.map_apply,
    cutWeightEquiv_apply g iota lam d π hg hdim hsep hex x p q rfl, h]
  have hq : q.val = chartMonomial J (lam + π x) * ∏ i : Fin n, qClass hg hdim i ^ t.val i.succ :=
    residualBasis_eq_prod hg hdim (lam + π x) d t
  rw [hq]

/-- The residual rotation weight of this vector is d minus the exponent of y. -/
theorem cutResidualBasis_rotation (x : X) (t : BasisIndex n (slack (lam + π x)) d) (c : Kˣ) :
    residualRotationCutPull g iota lam d c (B x t).val.val =
      ((c : K) ^ (d - t.val 0)) • (B x t).val.val := by
  let p := residualBasis hg hdim (lam + π x) d t
  let q := includeWeight g iota lam d π hex x p
  rw [cutResidualBasis, Module.Basis.map_apply,
    cutWeightEquiv_apply g iota lam d π hg hdim hsep hex x p q rfl]
  apply polynomialCutEquiv_rotation
  rw [← Nat.eq_sub_of_add_eq (dropY_degree_add_y t)]
  exact rotationPull_residualBasis hg hdim (lam + π x) d t c

include hg hdim hsep hex in
theorem finiteDimensional_cutResidualWeight (x : X) : FiniteDimensional K (W x) :=
  Module.Finite.of_basis (B x)

include hg hdim hsep hex in
/-- The cut multiplicity, including both the boundary and the zero case. -/
theorem finrank_cutResidualWeight (x : X) :
    Module.finrank K (W x) =
      if slack (lam + π x) ≤ d then (d - slack (lam + π x) + n).choose n else 0 := by
  rw [Module.finrank_eq_nat_card_basis (B x), card_basisIndex]

include hg hdim hsep hex in
theorem cutResidualWeight_eq_bot_iff (x : X) :
    W x = ⊥ ↔ d < slack (lam + π x) := by
  let _ := finiteDimensional_cutResidualWeight g iota lam d π hg hdim hsep hex x
  rw [← Submodule.finrank_eq_zero,
    finrank_cutResidualWeight g iota lam d π hg hdim hsep hex x]
  split
  · next h => exact iff_of_false (Nat.choose_ne_zero (Nat.le_add_left _ _)) (not_lt.mpr h)
  · next h => exact iff_of_true rfl (Nat.lt_of_not_ge h)

end Cutting.Hypertoric

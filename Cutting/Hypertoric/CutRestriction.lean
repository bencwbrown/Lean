module

public import Cutting.Hypertoric.CutExtension

/-!
# Restriction is an isomorphism in degree one

Injectivity uses one nonempty joint chart if one exists. Otherwise all
degree-one monomials vanish, and hence so does the whole source. For
surjectivity we use the polynomial extension on the joint open.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial PrimeSpectrum

variable {ι K Y ρ : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d : ℕ)

local notation "J" => momentIdeal g
local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)
local notation "U" => semistableOpen (momentIdeal g) iota lam
local notation "T" => Regular (cylinder (semistableOpen (momentIdeal g) iota lam))
local notation "S" => CutRegular (momentIdeal g) iota lam d
local notation "W" => jointSpace (momentIdeal g) iota lam d
local notation "res" => cutRestrict (momentIdeal g) iota lam d
local notation "toProd" => productPolynomial (momentIdeal g) iota lam
local notation "toCut" => cutPolynomial (momentIdeal g) iota lam d

/-- Restriction to the joint open, viewed as descent in the quotient presentation. -/
def restrictInvariant : invariantSections g iota lam 1 d →ₗ[K] cutSections g iota lam d 1 :=
  (cutRestrict J iota lam d).toLinearMap.restrict fun s hs =>
    cutRestrict_mem g iota lam d 1 (by rwa [one_mul])

variable [CharZero K] [(extendedIdeal (momentIdeal g)).IsPrime]

theorem restrictInvariant_injective (hsep : SeparatesWeights K Y) :
    Function.Injective (restrictInvariant g iota lam d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  obtain ⟨p, hp, he⟩ := exists_joint_polynomial g iota lam d hsep 1
    (s := s.val) (by rw [one_mul]; exact s.property)
  have he0 : toCut p = 0 := by
    change res (toProd p) = 0
    rw [he]
    exact congrArg Subtype.val hs
  have hp0 : p = 0 := by
    by_cases h : ∃ e, CutGrade iota lam d 1 e ∧ cutMono J e ≠ 0
    · obtain ⟨e, h₁, h₂⟩ := h
      have hinj : Function.Injective (toCut) :=
        Regular.injective h₂ (cutChart_le J iota lam d Nat.one_pos h₁)
      exact hinj (he0.trans (map_zero (toCut)).symm)
    · clear he he0
      rw [jointSpace] at hp
      induction hp using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨e, he, rfl⟩ := hm
        by_contra hn
        exact h ⟨e, he, hn⟩
      | zero => rfl
      | add _ _ _ _ ha hb => rw [ha, hb, zero_add]
      | smul c _ _ ha => rw [ha, smul_zero]
  apply Subtype.ext
  rw [hp0, map_zero] at he
  exact he.symm

variable [Fintype ρ] {g} {n : ℕ} (hg : LinearIndependent K g)
  (hdim : Fintype.card ι = Fintype.card ρ + n) (hsep : SeparatesWeights K Y)

include hg hdim hsep in
theorem restrictInvariant_surjective :
    Function.Surjective (restrictInvariant g iota lam d) := by
  intro s
  obtain ⟨p, hp, he⟩ := extend_cutSection iota lam d hg hdim hsep s.property
  have h := (mem_invariantSections_polynomial g iota lam d hsep 1 p).mpr hp
  rw [one_mul] at h
  exact ⟨⟨_, h⟩, Subtype.ext he⟩

/-- The middle and last arrows in the definition of Ψ_d. -/
def cutRestrictionEquiv : invariantSections g iota lam 1 d ≃ₗ[K] cutSections g iota lam d 1 :=
  LinearEquiv.ofBijective (restrictInvariant g iota lam d)
    ⟨restrictInvariant_injective g iota lam d hsep,
      restrictInvariant_surjective iota lam d hg hdim hsep⟩

end Cutting.Hypertoric

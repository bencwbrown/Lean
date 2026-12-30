module

public import Cutting.Hypertoric.Theorem56i
public import Cutting.Hypertoric.FilteredCharacter

/-!
# Residual characters of sections on the cut

Test the character on every ambient lift t. The inverse character of
the frame removes λ, so the eigenvalue of a section of weight x is
t(π*x). We prove that the full eigenspace comes from the filtered
polynomial component of difference λ + π*x.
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

/-- The weight-x eigenspace inside the section space on the joint open.
The action on sections is independent of the lift by `ambientCutPull_congr`. -/
def cutResidualWeight (x : X) : Submodule K C where
  carrier := {s | ∀ t, ambientCutPull g iota lam d t s.val = (t (ofAdd (π x)) : K) • s.val}
  zero_mem' t := by rw [Submodule.coe_zero, map_zero, smul_zero]
  add_mem' := by
    intro a b ha hb t
    rw [Submodule.coe_add, map_add, ha t, hb t, smul_add]
  smul_mem' := by
    intro k a ha t
    rw [Submodule.coe_smul_of_tower, map_smul, ha t, smul_comm]

local notation "P" => fun x => filteredWeight (momentIdeal g) (lam + π x) d
local notation "W" => cutResidualWeight g iota lam d π

theorem mem_cutResidualWeight (x : X) (s : C) :
    s ∈ W x ↔ ∀ t, ambientCutPull g iota lam d t s.val = (t (ofAdd (π x)) : K) • s.val :=
  Iff.rfl

variable [Fintype ρ] [CharZero K] [(extendedIdeal (momentIdeal g)).IsPrime]
  {n : ℕ} (hg : LinearIndependent K g) (hdim : Fintype.card ι = Fintype.card ρ + n)
  (hsep : SeparatesWeights K Y)

local notation "res" => restrictFibre (momentIdeal g) iota lam
local notation "Ψ" => psiD g iota lam d hg hdim hsep

/-- Restriction to the original semistable locus in tensor degree one. -/
def filteredRestriction : F ≃ₗ[K] filteredSections g iota lam 1 d :=
  (Submodule.equivMapOfInjective (res).toLinearMap (restrict_injective J iota lam) (F)).trans
    (LinearEquiv.ofEq _ _ (by
      have h := filteredSemiInvariant_restrict g iota lam hsep 1 d
      rw [one_smul] at h
      exact h))

omit [Fintype ρ] in
theorem filteredRestriction_apply (p : F) :
    (filteredRestriction g iota lam d hsep p).val = res p.val := rfl

/-- Restrict a polynomial class, homogenise, and descend to the cut. -/
def polynomialCutEquiv : F ≃ₗ[K] C :=
  (filteredRestriction g iota lam d hsep).trans (Ψ)

local notation "E" => polynomialCutEquiv g iota lam d hg hdim hsep

/-- The character equation can be checked before either restriction. -/
theorem polynomialCutEquiv_mem_iff (hex : π.range = iota.ker) (x : X) (p : F) :
    E p ∈ W x ↔ p.val ∈ P x := by
  have hu : iota (π x) = 0 := by
    rw [← AddMonoidHom.mem_ker, ← hex]
    exact ⟨x, rfl⟩
  rw [mem_cutResidualWeight, mem_filteredWeight_iff_ambient J iota lam (π x) d hu,
    and_iff_right p.property]
  let s := filteredRestriction g iota lam d hsep p
  apply forall_congr'
  intro t
  let a := (t (ofAdd (π x)) : K)
  change ambientCutPull g iota lam d t (Ψ s).val = a • (Ψ s).val ↔ _
  rw [← psiD_ambient g iota lam d hg hdim hsep, ← Submodule.coe_smul_of_tower,
    ← map_smul (Ψ), Subtype.val_inj, (Ψ).injective.eq_iff]
  rw [← Subtype.val_inj, Submodule.coe_smul_of_tower]
  change ambientOpenPull J iota lam 1 t (res p.val) = a • res p.val ↔ _
  rw [ambientOpenPull_restrict, ← map_smul (res), (restrict_injective J iota lam).eq_iff]

variable (hex : π.range = iota.ker)

/-- Forget the full exponent difference, retaining the reducing character. -/
def includeWeight (x : X) : (P x) →ₗ[K] F :=
  Submodule.inclusion (by
    intro p hp
    have hu : iota (π x) = 0 := by
      rw [← AddMonoidHom.mem_ker, ← hex]
      exact ⟨x, rfl⟩
    exact ((mem_filteredWeight_iff_ambient J iota lam (π x) d hu p).mp hp).1)

/-- The equivalence on one weight, including weights whose spaces are zero. -/
def cutWeightEquiv (x : X) : (P x) ≃ₗ[K] W x := by
  let j := includeWeight g iota lam d π hex x
  let f : (P x) →ₗ[K] W x := ((E).toLinearMap.comp j).codRestrict (W x)
    (fun p => (polynomialCutEquiv_mem_iff g iota lam d π hg hdim hsep hex x (j p)).mpr p.property)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro p q h
    have he := congrArg Subtype.val h
    change E (j p) = E (j q) at he
    have he' := congrArg Subtype.val ((E).injective he)
    exact Subtype.ext he'
  · intro s
    obtain ⟨p, hp⟩ := (E).surjective s.val
    have hw : p.val ∈ P x := (polynomialCutEquiv_mem_iff g iota lam d π hg hdim hsep hex x p).mp
      (hp.symm ▸ s.property)
    exact ⟨⟨p.val, hw⟩, Subtype.ext hp⟩

theorem cutWeightEquiv_apply (x : X) (p : P x) (q : F) (hp : p.val = q.val) :
    (cutWeightEquiv g iota lam d π hg hdim hsep hex x p).val = E q :=
  congrArg (E) (show includeWeight g iota lam d π hex x p = q from Subtype.ext hp)

end Cutting.Hypertoric

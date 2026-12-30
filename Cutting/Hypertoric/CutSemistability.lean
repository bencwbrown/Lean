module

public import Cutting.Hypertoric.CutSections

/-!
# Semistability detected by invariant sections

On the original semistable locus times the auxiliary line, nonvanishing
of an invariant section in a positive tensor power means that its germ
is a unit. Extending the section to a joint polynomial identifies this
condition with membership in the joint semistable open.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial

variable {ι K Y ρ : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d : ℕ)
  [CharZero K] [(extendedIdeal (momentIdeal g)).IsPrime]

local notation "J" => momentIdeal g
local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)
local notation "U" => semistableOpen (momentIdeal g) iota lam
local notation "toProd" => productPolynomial (momentIdeal g) iota lam

/-- The chart description of the cut agrees with semistability defined by
invariant sections of the positive tensor powers on the cylinder. -/
theorem mem_cutOpen_iff_invariantSections (hsep : SeparatesWeights K Y) (x : ↥(cylinder U)) :
    x.val ∈ cutOpen J iota lam d ↔ ∃ n : ℕ, 0 < n ∧
      ∃ s : invariantSections g iota lam n (n*d), IsUnit (s.val.val x) := by
  have hunit (p : (Q)[X]) : IsUnit ((toProd p).val x) ↔ p ∉ x.val.asIdeal :=
    IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime x.val.asIdeal) x.val.asIdeal p
  rw [mem_cutOpen_iff_jointSpace]
  constructor
  · rintro ⟨n, hn, p, hp, hx⟩
    exact ⟨n, hn, ⟨toProd p, (mem_invariantSections_polynomial g iota lam d hsep n p).mpr hp⟩,
      (hunit p).mpr hx⟩
  · rintro ⟨n, hn, s, hs⟩
    obtain ⟨p, hp, he⟩ := exists_joint_polynomial g iota lam d hsep n s.property
    refine ⟨n, hn, p, hp, (hunit p).mp ?_⟩
    rwa [he]

end Cutting.Hypertoric

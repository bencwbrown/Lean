module

public import Cutting.Hypertoric.Equivariant
public import Cutting.Hypertoric.InvariantPolynomial
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# The rotation filtration of sections

Part II defines the cut filtration by eigenspaces in §5 and computes it by
counting polynomial representatives in §6. A relation in the quotient
could mix representatives, so the identification requires a proof.
Independence of the actual rotation eigenspaces lets us discard every term
of a representative whose degree differs from its eigenweight.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The sum of the rotation weight spaces is direct. -/
theorem rotationSpace_iSupIndep {R : Type*} [CommRing R] [Algebra K R]
    (E : Submodule K R) (rot : Kˣ → Module.End K R) :
    iSupIndep (rotationSpace E rot) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hs
  exact rotationSpace_sum_eq_zero E rot s id Function.injective_id v hv hs

section Fibre

variable {ι ρ Y : Type*} [Fintype ι] [AddCommGroup Y]
    (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (ν : Y)

local notation "J" => momentIdeal g
local notation "E" => semiInvariant (momentIdeal g) iota ν
local notation "q" => Ideal.Quotient.mk (extendedIdeal (momentIdeal g))

omit [CharZero K] in
theorem monomial_mem_rotationSpace (a : (ι ⊕ ι) →₀ ℕ)
    (ha : iota (difference a) = ν) :
    q (monomial a 1) ∈ rotationSpace E (fun c => (rotationPull g c).toLinearMap) (rotationDegree a) := by
  rw [mem_rotationSpace_iff]
  constructor
  · rw [semiInvariant_eq_span]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  · intro c
    change rotationPull g c (q (monomial a 1)) = _
    rw [rotationPull_mk, polynomialRotation_monomial, zpow_natCast]
    exact map_smul (Ideal.Quotient.mkₐ K (extendedIdeal J)) _ _

/-- Every eigenvector admits a representative with exactly that rotation
degree. This also covers a negative integer weight, when the span is zero. -/
theorem rotationSpace_eq_span (i : ℤ) :
    rotationSpace E (fun c => (rotationPull g c).toLinearMap) i =
      Submodule.span K ((fun a => q (monomial a 1)) ''
        {a | iota (difference a) = ν ∧ (rotationDegree a : ℤ) = i}) := by
  let W := rotationSpace E (fun c => (rotationPull g c).toLinearMap)
  let P := Submodule.span K ((fun a => q (monomial a 1)) ''
    {a | iota (difference a) = ν ∧ (rotationDegree a : ℤ) = i})
  have hP : P ≤ W i := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ⟨ha, hi⟩, rfl⟩
    rw [← hi]
    exact monomial_mem_rotationSpace g iota ν a ha
  refine le_antisymm ?_ hP
  let other := ⨆ j : ℤ, ⨆ (_ : j ≠ i), W j
  have hs : E ≤ P ⊔ other := by
    rw [semiInvariant_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    by_cases hi : (rotationDegree a : ℤ) = i
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, ⟨ha, hi⟩, rfl⟩)
    · apply Submodule.mem_sup_right
      apply Submodule.mem_iSup_of_mem (rotationDegree a : ℤ)
      exact Submodule.mem_iSup_of_mem hi (monomial_mem_rotationSpace g iota ν a ha)
  intro x hx
  have hx' : x ∈ E := hx.1
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hs hx')
  have hz' : z ∈ W i := by
    simpa only [add_sub_cancel_left] using (W i).sub_mem hx (hP hy)
  have hzero := Submodule.disjoint_def.mp (rotationSpace_iSupIndep E (fun c => (rotationPull g c).toLinearMap) i) z hz' hz
  rwa [hzero, add_zero]

/-- The nonnegative grading of the quotient is intrinsic to the action. -/
theorem rotationSpace_eq_bot_of_neg {i : ℤ} (hi : i < 0) :
    rotationSpace E (fun c => (rotationPull g c).toLinearMap) i = ⊥ := by
  have hempty : {a | iota (difference a) = ν ∧ (rotationDegree a : ℤ) = i} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
    rintro ⟨_, ha⟩
    omega
  rw [rotationSpace_eq_span, hempty, Set.image_empty, Submodule.span_empty]

variable (lam : ι → ℤ)

/-- The eigenspace filtration agrees with the filtration used to count
monomials in Theorem 6.1, in every tensor power. -/
theorem cutFiltration_eq_filteredSemiInvariant (m h : ℕ) :
    cutFiltration (semiInvariant J iota (m • iota lam)) (fun c => (rotationPull g c).toLinearMap) h =
      filteredSemiInvariant J iota (m • lam) h := by
  rw [filteredSemiInvariant, restrictSupport_eq_span, Submodule.map_span, Set.image_image,
    map_nsmul]
  apply le_antisymm
  · apply iSup₂_le
    intro i hi
    rw [rotationSpace_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ⟨ha, he⟩, rfl⟩
    exact Submodule.subset_span ⟨a, ⟨ha, by omega⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ⟨ha, hh⟩, rfl⟩
    exact mem_cutFiltration_of_weight _ _ _ (Int.ofNat_le.mpr hh)
      (monomial_mem_rotationSpace g iota _ a ha)

variable (hsep : SeparatesWeights K Y) [(extendedIdeal (momentIdeal g)).IsPrime]

omit [CharZero K] in
include hsep in
/-- Restriction identifies each individual integer weight space. -/
theorem rotationSpace_restrict (m : ℕ) (i : ℤ) :
    (rotationSpace (semiInvariant J iota (m • iota lam)) (fun c => (rotationPull g c).toLinearMap) i).map
        (restrictFibre J iota lam).toLinearMap =
      rotationSpace (descentSections J iota lam m)
        (fun c => (rotationOpenPull iota lam g c).toLinearMap) i := by
  ext s
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_rotationSpace_iff] at ha ⊢
    refine ⟨restrict_mem J iota lam hsep m ha.1, fun c => ?_⟩
    change rotationOpenPull iota lam g c (restrictFibre J iota lam a) =
      ((c : K) ^ i) • restrictFibre J iota lam a
    have he : rotationPull g c a = ((c : K) ^ i) • a := ha.2 c
    rw [rotationOpenPull_restrict, he, map_smul]
  · intro hs
    rw [mem_rotationSpace_iff] at hs
    obtain ⟨a, ⟨ha, rfl⟩, _⟩ := extend_section J iota lam hsep m hs.1
    refine ⟨a, (mem_rotationSpace_iff _ _ _ _).mpr ⟨ha, fun c => ?_⟩, rfl⟩
    apply restrict_injective J iota lam
    change restrictFibre J iota lam (rotationPull g c a) =
      restrictFibre J iota lam (((c : K) ^ i) • a)
    rw [← rotationOpenPull_restrict, map_smul]
    exact hs.2 c

include hsep in
/-- The polynomial image used in §6 is the entire cut filtration of
regular sections in the quotient presentation. -/
theorem filteredSemiInvariant_restrict (m h : ℕ) :
    (filteredSemiInvariant J iota (m • lam) h).map (restrictFibre J iota lam).toLinearMap =
      cutFiltration (descentSections J iota lam m)
        (fun c => (rotationOpenPull iota lam g c).toLinearMap) h := by
  rw [← cutFiltration_eq_filteredSemiInvariant g iota lam m h]
  simp only [cutFiltration, Submodule.map_iSup, rotationSpace_restrict g iota lam hsep m]

include hsep in
/-- The dimension formula for filtered monomial classes also computes
the dimension of the filtration defined by rotation of regular sections. -/
theorem finrank_cutFiltration (m h : ℕ) :
    Module.finrank K (cutFiltration (descentSections J iota lam m)
      (fun c => (rotationOpenPull iota lam g c).toLinearMap) h) =
    Module.finrank K (filteredSemiInvariant J iota (m • lam) h) := by
  rw [← filteredSemiInvariant_restrict g iota lam hsep m h]
  exact (Submodule.equivMapOfInjective (restrictFibre J iota lam).toLinearMap
    (restrict_injective J iota lam) (filteredSemiInvariant J iota (m • lam) h)).finrank_eq.symm

include hsep in
/-- The filtration exhausts the sections, since every monomial has a
finite rotation degree. -/
theorem iSup_cutFiltration_eq (m : ℕ) :
    (⨆ h : ℕ, cutFiltration (descentSections J iota lam m)
      (fun c => (rotationOpenPull iota lam g c).toLinearMap) h) =
    descentSections J iota lam m := by
  simp only [← filteredSemiInvariant_restrict g iota lam hsep m]
  rw [← Submodule.map_iSup, ← restriction_image J iota lam hsep m]
  apply congrArg (Submodule.map (restrictFibre J iota lam).toLinearMap)
  apply le_antisymm
  · apply iSup_le
    intro h
    refine Submodule.map_mono (restrictSupport_mono K ?_)
    rintro a ⟨ha, _⟩
    rw [map_nsmul] at ha
    exact ha
  · rw [semiInvariant_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    apply Submodule.mem_iSup_of_mem (rotationDegree a)
    rw [filteredSemiInvariant, restrictSupport_eq_span, Submodule.map_span, Set.image_image,
      map_nsmul]
    exact Submodule.subset_span ⟨a, ⟨ha, le_rfl⟩, rfl⟩

end Fibre

end Cutting.Hypertoric

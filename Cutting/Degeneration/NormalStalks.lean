module

public import Cutting.Degeneration.NormalDescent
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Normality of the stalks of Proj

In the ordinary localisation at a prime the denominator of a quotient
need not be homogeneous. At least one homogeneous component of that
denominator lies outside the prime. Projecting the numerator onto the
same degree gives a witness for divisibility in the degree-zero ring.
This permits descent of integral closedness from the ordinary localisation.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open HomogeneousLocalization AlgebraicGeometry

variable {A σ : Type*} [CommRing A] [IsDomain A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The homogeneous localisation of a domain embeds in the ordinary one. -/
theorem homogeneousLocalization_isDomain {S : Submonoid A} (hS : S ≤ nonZeroDivisors A) :
    IsDomain (HomogeneousLocalization 𝒜 S) := by
  have := IsLocalization.isDomain_localization hS
  exact Function.Injective.isDomain
    (algebraMap (HomogeneousLocalization 𝒜 S) (Localization S)) (val_injective S)

variable (P : Ideal A) [P.IsPrime]

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
private theorem eq_mul_fraction_iff (a b : AtPrime 𝒜 P) (c : A) (d : P.primeCompl) :
    b.val = a.val * Localization.mk c d ↔
      (a.den * b.num) * d.val = (a.num * b.den) * c := by
  rw [a.eq_num_div_den, b.eq_num_div_den, Localization.mk_eq_mk',
    ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq',
    (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors).eq_iff]
  simp only [Submonoid.coe_mul, mul_assoc, mul_left_comm, mul_comm]

/-- A quotient of two degree-zero fractions in the ordinary localisation
can itself be represented by a fraction of degree zero. -/
theorem homogeneousLocalizationAtPrime_reflects_dvd (a b : AtPrime 𝒜 P)
    (h : a.val ∣ b.val) : a ∣ b := by
  classical
  obtain ⟨w, hw⟩ := h
  obtain ⟨c, d, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl w
  rw [← Localization.mk_eq_mk', eq_mul_fraction_iff] at hw
  have hd : ∃ i, (DirectSum.decompose 𝒜 d.val i : A) ∉ P := by
    by_contra! h
    apply d.property
    rw [← DirectSum.sum_support_decompose 𝒜 d.val]
    exact Ideal.sum_mem P fun i _ => h i
  obtain ⟨i, hi⟩ := hd
  refine ⟨HomogeneousLocalization.mk
    ⟨i, DirectSum.decompose 𝒜 c i, DirectSum.decompose 𝒜 d.val i, hi⟩, val_injective _ ?_⟩
  rw [val_mul, val_mk, eq_mul_fraction_iff]
  have ha : a.den * b.num ∈ 𝒜 (a.deg + b.deg) :=
    SetLike.mul_mem_graded a.den_mem_deg b.num_mem_deg
  have hb : a.num * b.den ∈ 𝒜 (a.deg + b.deg) :=
    SetLike.mul_mem_graded a.num_mem_deg b.den_mem_deg
  have he := congrArg (fun x : A => (DirectSum.decompose 𝒜 x (a.deg + b.deg + i) : A)) hw
  dsimp only at he
  rw [DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 ha,
    DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 hb] at he
  exact he

/-- Integral closedness passes to the degree-zero localisation at a prime. -/
theorem homogeneousLocalizationAtPrime_isIntegrallyClosed [IsIntegrallyClosed A] :
    IsIntegrallyClosed (AtPrime 𝒜 P) := by
  have : IsDomain (AtPrime 𝒜 P) :=
    homogeneousLocalization_isDomain 𝒜 P.primeCompl_le_nonZeroDivisors
  have := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have := isIntegrallyClosed_of_isLocalization (Localization P.primeCompl)
    P.primeCompl P.primeCompl_le_nonZeroDivisors
  exact isIntegrallyClosed_of_reflects_dvd
    (algebraMap (AtPrime 𝒜 P) (Localization P.primeCompl))
    (val_injective _) (homogeneousLocalizationAtPrime_reflects_dvd 𝒜 P)

/-- The local rings of the projective spectrum of a graded domain are domains. -/
theorem projStalk_isDomain (x : Proj 𝒜) : IsDomain ((Proj 𝒜).presheaf.stalk x) := by
  have hp : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  have : IsDomain (AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal) :=
    homogeneousLocalization_isDomain 𝒜 x.asHomogeneousIdeal.toIdeal.primeCompl_le_nonZeroDivisors
  let e : (Proj 𝒜).presheaf.stalk x ≃+* AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal :=
    (Proj.stalkIso 𝒜 x).commRingCatIsoToRingEquiv
  exact e.injective.isDomain e.toRingHom

/-- The local rings of the projective spectrum of a normal graded domain
are integrally closed. No generation in degree one is required. -/
theorem projStalk_isIntegrallyClosed [IsIntegrallyClosed A] (x : Proj 𝒜) :
    IsIntegrallyClosed ((Proj 𝒜).presheaf.stalk x) := by
  have hp : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  have := homogeneousLocalizationAtPrime_isIntegrallyClosed 𝒜 x.asHomogeneousIdeal.toIdeal
  let e : (Proj 𝒜).presheaf.stalk x ≃+* AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal :=
    (Proj.stalkIso 𝒜 x).commRingCatIsoToRingEquiv
  exact IsIntegrallyClosed.of_equiv e.symm

end Cutting.Degeneration

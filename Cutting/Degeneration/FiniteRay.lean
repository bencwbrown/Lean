module

public import Cutting.Degeneration.Graded
public import Cutting.Degeneration.RawCone
public import Mathlib.RingTheory.FiniteType

/-!
# Finite generation before and after reduction

The original monomials multiply by addition of their raw exponents for
every value of τ. We can therefore use one finite list of raw monomials
for the whole ray algebra, without lifting any generators from the limit.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open MvPolynomial Cutting.Hypertoric

variable {ι M R : Type} [Fintype ι] [AddCommGroup M] [CommRing R] {n : ℕ}
  (F : ι → Coeff R n) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

/-- The class of an arbitrary monomial in the tagged polynomial algebra. -/
def rawTag (a : RawLabel ι n) : Tagged F :=
  AddMonoidAlgebra.single a.1 (raw F a.2.1 a.2.2)

omit [Fintype ι] in
theorem rawTag_zero : rawTag F 0 = 1 := by
  change AddMonoidAlgebra.single 0 (raw F 0 0) = _
  have h : raw F 0 0 = 1 := by simp [raw, monomial_zero']
  rw [h]
  rfl

omit [Fintype ι] in
theorem rawTag_add (a b : RawLabel ι n) : rawTag F (a+b) = rawTag F a * rawTag F b := by
  simp only [rawTag, raw, Prod.fst_add, Prod.snd_add, AddMonoidAlgebra.single_mul_single,
    ← map_mul, monomial_mul_monomial, mul_one]

theorem rawTag_mem {a : RawLabel ι n} (ha : a ∈ rawCone L lam d n)
    (hF : ∀ i, (F i).IsHomogeneous 1) : rawTag F a ∈ ray F L lam d hF := by
  obtain ⟨x, hx, hd⟩ := ha
  change rawTag F a ∈ raySpan F L lam d
  apply Submodule.subset_span
  refine ⟨a.1, x, raw F a.2.1 a.2.2, ?_, rfl⟩
  exact Submodule.subset_span ⟨a.2.1, a.2.2, hx, hd, rfl⟩

/-- A set generating the raw exponent monoid suffices in the quotient. -/
theorem adjoin_rawTag (hF : ∀ i, (F i).IsHomogeneous 1) {S : Set (RawLabel ι n)}
    (hS : AddSubmonoid.closure S = rawCone L lam d n) :
    Algebra.adjoin R (rawTag F '' S) = ray F L lam d hF := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨a, ha, rfl⟩
    apply rawTag_mem F L lam d _ hF
    rw [← hS]
    exact AddSubmonoid.subset_closure ha
  · let B := Algebra.adjoin R (rawTag F '' S)
    have hm (a : RawLabel ι n) (ha : a ∈ rawCone L lam d n) : rawTag F a ∈ B := by
      rw [← hS] at ha
      induction ha using AddSubmonoid.closure_induction with
      | mem a ha => exact Algebra.subset_adjoin ⟨a, ha, rfl⟩
      | zero => rw [rawTag_zero]; exact B.one_mem
      | add _ _ _ _ hx hy => rw [rawTag_add]; exact B.mul_mem hx hy
    change raySpan F L lam d ≤ B.toSubmodule
    apply Submodule.span_le.mpr
    rintro _ ⟨m, x, u, hu, rfl⟩
    change AddMonoidAlgebra.single m u ∈ B.toSubmodule
    unfold piece at hu
    induction hu using Submodule.span_induction with
    | zero => rw [AddMonoidAlgebra.single_zero]; exact B.toSubmodule.zero_mem
    | add _ _ _ _ hu hv =>
      rw [AddMonoidAlgebra.single_add]
      exact B.toSubmodule.add_mem hu hv
    | smul a _ _ hu =>
      rw [← AddMonoidAlgebra.smul_single]
      exact B.toSubmodule.smul_mem a hu
    | mem _ ha =>
      obtain ⟨e, k, he, hk, rfl⟩ := ha
      exact hm (m, e, k) ⟨x, he, hk⟩

theorem ray_finiteType (hF : ∀ i, (F i).IsHomogeneous 1) :
    Algebra.FiniteType R (ray F L lam d hF) := by
  obtain ⟨S, hS, hf⟩ := (AddSubmonoid.fg_iff _).mp (rawCone_fg L lam d n)
  exact (Subalgebra.fg_iff_finiteType _).mp
    (Subalgebra.fg_def.mpr ⟨_, hf.image (rawTag F), adjoin_rawTag F L lam d hF hS⟩)

end Cutting.Degeneration

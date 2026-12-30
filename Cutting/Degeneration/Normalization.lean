module

public import Cutting.Degeneration.PairRing
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Normalising the axial coefficients

The pullback of the change of coordinates fixes z and replaces the
original w by c times the normalised w, over the same coefficient ring.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open MvPolynomial

variable {ι R : Type} [CommRing R]

def scaleW (c : ι → R) : MvPolynomial (ι ⊕ ι) R →ₐ[R] MvPolynomial (ι ⊕ ι) R :=
  aeval (Sum.elim (fun i => X (.inl i)) (fun i => C (c i) * X (.inr i)))

private theorem scaleW_relation (F G c : ι → R) (h : ∀ i, F i = c i * G i) (i : ι) :
    scaleW c (X (.inl i) * X (.inr i) - C (F i)) ∈ relations G := by
  simp only [scaleW, map_sub, map_mul, aeval_X, aeval_C, Sum.elim_inl, Sum.elim_inr,
    MvPolynomial.algebraMap_eq, h i]
  rw [mul_left_comm, ← mul_sub]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

/-- Multiplying the ith relation by the ith coefficient gives a map on quotients. -/
def scalePair (F G c : ι → R) (h : ∀ i, F i = c i * G i) :
    PairRing F →ₐ[R] PairRing G :=
  Ideal.Quotient.liftₐ (relations F)
    ((Ideal.Quotient.mkₐ R (relations G)).comp (scaleW c)) (by
      have hle : relations F ≤ (relations G).comap (scaleW c).toRingHom := by
        apply Ideal.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact Ideal.mem_comap.mpr (scaleW_relation F G c h i)
      exact fun _ hf => Ideal.Quotient.eq_zero_iff_mem.mpr (hle hf))

theorem scalePair_comp (F G c b : ι → R) (hc : ∀ i, F i = c i * G i)
    (hb : ∀ i, G i = b i * F i) (h : ∀ i, c i * b i = 1) :
    (scalePair G F b hb).comp (scalePair F G c hc) = AlgHom.id R _ := by
  have he : (scaleW b).comp (scaleW c) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    rintro (i | i)
    · simp [scaleW]
    · simp only [scaleW, AlgHom.comp_apply, aeval_X, Sum.elim_inr, map_mul, aeval_C,
        AlgHom.id_apply, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, h, map_one, one_mul]
  apply AlgHom.ext
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (relations F) (((scaleW b).comp (scaleW c)) f) = _
  rw [he]
  rfl

variable (F : ι → R) (c : ι → Rˣ)

/-- Normalisation by the nonvanishing axial coefficients, over any base ring. -/
def normalizePairEquiv : PairRing (fun i => (c i : R) * F i) ≃ₐ[R] PairRing F :=
  let h : ∀ i, F i = (↑(c i)⁻¹ : R) * ((c i : R) * F i) :=
    fun i => by rw [← mul_assoc, Units.inv_mul, one_mul]
  AlgEquiv.ofAlgHom (scalePair (fun i => (c i : R) * F i) F (fun i => (c i : R)) (fun _ => rfl))
    (scalePair F _ (fun i => (↑(c i)⁻¹ : R)) h)
    (scalePair_comp _ _ _ _ _ _ (fun i => (c i).inv_mul))
    (scalePair_comp _ _ _ _ _ _ (fun i => (c i).val_inv))

@[simp] theorem normalizePairEquiv_z (i : ι) :
    normalizePairEquiv F c (Ideal.Quotient.mk _ (X (.inl i))) =
      Ideal.Quotient.mk (relations F) (X (.inl i)) := by
  change Ideal.Quotient.mk (relations F) (scaleW (fun i => (c i : R)) (X (.inl i))) = _
  simp [scaleW]

@[simp] theorem normalizePairEquiv_w (i : ι) :
    normalizePairEquiv F c (Ideal.Quotient.mk _ (X (.inr i))) =
      (c i : R) • Ideal.Quotient.mk (relations F) (X (.inr i)) := by
  change Ideal.Quotient.mk (relations F) (scaleW (fun i => (c i : R)) (X (.inr i))) = _
  rw [scaleW, aeval_X, Sum.elim_inr, ← smul_eq_C_mul]
  exact map_smul (Ideal.Quotient.mkₐ R (relations F)) _ _

end Cutting.Degeneration

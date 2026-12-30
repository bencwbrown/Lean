module

public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localisation after scalar extension

An algebra presentation by scalar extension is compatible with
inverting any element of the original algebra. On fractions the new
comparison is the ordinary localisation map multiplied by the scalar.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open scoped TensorProduct

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra S B]
  (g : A →+* B) (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = g a) (f : A)

/-- Transport localisation along a presentation of the new algebra over S. -/
def localizedTensorEquiv (he : ∀ a, e (1 ⊗ₜ[R] a) = g a) (f : A) :
    S ⊗[R] Localization.Away f ≃ₐ[S] Localization.Away (g f) :=
  (IsLocalization.Away.tensorProductEquivTMulRight R S f (Localization.Away f)).trans
    (IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers ((1 : S) ⊗ₜ[R] f))
      (T := Submonoid.powers (g f)) _ _ e (by rw [Submonoid.map_powers, he]))

theorem localizedTensorEquiv_tmul (s : S) (a : Localization.Away f) :
    localizedTensorEquiv g e he f (s ⊗ₜ[R] a) = s • Localization.awayMap g f a := by
  have h : (localizedTensorEquiv g e he f).toAlgHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := R) (A := S)).toRingHom =
      Localization.awayMap g f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext x
    change localizedTensorEquiv g e he f (1 ⊗ₜ[R] algebraMap A (Localization.Away f) x) =
      Localization.awayMap g f (algebraMap A (Localization.Away f) x)
    rw [localizedTensorEquiv, AlgEquiv.trans_apply,
      IsLocalization.Away.tensorProductEquivTMulRight_tmul, IsLocalization.algEquivOfAlgEquiv_eq, he]
    exact (IsLocalization.map_eq _ _).symm
  have h' : localizedTensorEquiv g e he f (1 ⊗ₜ[R] a) = Localization.awayMap g f a :=
    DFunLike.congr_fun h a
  rw [← h', ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Cutting.Degeneration

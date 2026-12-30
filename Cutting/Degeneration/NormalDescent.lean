module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Descent of integral closedness

An inclusion of domains reflects divisibility if every fraction of the
smaller domain which belongs to the larger domain already belongs to the
smaller one. This criterion applies both to monomials in a cone and to
fractions of degree zero on a projective scheme.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

/-- Integral closedness descends along an inclusion that reflects divisibility. -/
theorem isIntegrallyClosed_of_reflects_dvd {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsIntegrallyClosed S] (f : R →+* S)
    (hf : Function.Injective f) (hd : ∀ a b : R, f a ∣ f b → a ∣ b) :
    IsIntegrallyClosed R := by
  let g : FractionRing R →+* FractionRing S :=
    IsFractionRing.lift (g := (algebraMap S (FractionRing S)).comp f)
      ((IsFractionRing.injective S _).comp hf)
  have hg (r : R) : g (algebraMap R (FractionRing R) r) =
      algebraMap S (FractionRing S) (f r) := IsFractionRing.lift_algebraMap _ _
  refine (isIntegrallyClosed_iff (FractionRing R)).mpr ?_
  intro x hx
  have hi := hx.map_of_comp_eq f g (RingHom.ext fun r => (hg r).symm)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) x
  change x * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a at hab
  have he := congrArg g hab
  rw [map_mul, hg, hg, ← hy, ← map_mul] at he
  have hs := IsFractionRing.injective S (FractionRing S) he
  obtain ⟨c, hc⟩ := hd b a ⟨y, hs.symm.trans (mul_comm _ _)⟩
  refine ⟨c, mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    b.property) ?_⟩
  rw [hab, hc, map_mul, mul_comm]

end Cutting.Degeneration

module

public import Cutting.Degeneration.SchemeFamily
public import Cutting.Degeneration.TorusOrbit
public import Cutting.Degeneration.UnitProj
public import Cutting.Hypertoric.Support
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The scheme fibres in Theorem 2.1

The fibre here is a pullback in the category of schemes. We transport
normality and the open immersion to that pullback via the explicit
isomorphism with the projective spectrum of the cone algebra.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {K : Type} [Field K]

theorem NormalStalks.of_iso {X Y : Scheme.{0}} (e : X ≅ Y)
    (h : NormalStalks Y) : NormalStalks X := by
  intro x
  obtain ⟨hd, hn⟩ := h (e.hom x)
  let φ := (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  exact ⟨φ.symm.injective.isDomain φ.symm.toRingHom, IsIntegrallyClosed.of_equiv φ⟩

set_option maxHeartbeats 500000

variable {ι M : Type} [Fintype ι] [AddCommGroup M] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

abbrev schemeFibre (t : K) := pullback (projFamily A L lam d) (parameterPoint t)

abbrev fibreToBase (t : K) := pullback.snd (projFamily A L lam d) (parameterPoint t)

/-- Every unit fibre is isomorphic over K to the Proj at parameter one. -/
def unitFibreIso (hL : Function.Injective L) (u : Kˣ) :
    schemeFibre A L lam d (u : K) ≅ Proj (fibreGrade A L lam d 1) :=
  (fibre_isPullback A L lam d hL (u : K)).isoPullback.symm ≪≫ unitProjIso A u L lam d

@[reassoc]
theorem unitFibreIso_over (hL : Function.Injective L) (u : Kˣ) :
    (unitFibreIso A L lam d hL u).hom ≫ specialisedProj A L lam d 1 =
      fibreToBase A L lam d (u : K) := by
  rw [unitFibreIso, Iso.trans_hom, Category.assoc]
  erw [unitProjIso_over A u L lam d]
  exact (fibre_isPullback A L lam d hL (u : K)).isoPullback_inv_snd

/-- No nonemptiness or boundedness assumption is needed for normality of the local rings. -/
theorem centralFibre_normal (hL : Function.Injective L) :
    NormalStalks (schemeFibre A L lam d 0) :=
  NormalStalks.of_iso (centralFibreIso A L lam d hL) (coneProj_normal K L lam d (r+1) hL)

set_option maxHeartbeats 800000 in
/-- The family over the affine line and the central fibre over K.
The hypothesis hb rules out recession directions. The finite real
combination given by T and c witnesses nonemptiness of the base region. -/
theorem theorem21_proj
    (hb : ∀ x y, (∀ i, (lam + L x) i ≤ (lam + L y) i) → x = y)
    (hd : 0 < d) (T : Finset M) (c : M → ℝ)
    (h : ∀ i, 0 ≤ (lam i : ℝ) + ∑ x ∈ T, c x * (L x i : ℝ)) :
    Flat (projFamily A L lam d) ∧ IsProper (projFamily A L lam d) ∧
    IsProper (fibreToBase A L lam d 0) ∧
    AlgebraicGeometry.IsIntegral (schemeFibre A L lam d 0) ∧
    NormalStalks (schemeFibre A L lam d 0) ∧
    HasTorusTranslations (fibreToBase A L lam d 0) (M × (Fin (r+1) → ℤ)) := by
  have hL : Function.Injective L := fun x y hxy => hb x y (by rw [hxy]; exact fun _ => le_rfl)
  have hp := projFamily_proper A L lam d hb
  obtain ⟨hi, ht⟩ := coneProj_translations K L lam d (r+1) hL hd T c h
  let e := centralFibreIso A L lam d hL
  exact ⟨projFamily_flat A L lam d hL, hp, inferInstance,
    AlgebraicGeometry.IsIntegral.of_isIso e.inv, centralFibre_normal A L lam d hL,
    HasTorusTranslations.of_iso e (centralFibreIso_over A L lam d hL) ht⟩

/-- Apply the scheme result directly with a bounded nonempty real region.
Here lift embeds the lattice into its real span and U is the real extension of L. -/
theorem theorem21_bounded {κ : Type} (lift : M → κ → ℝ) (hi : Function.Injective lift)
    (hs : Submodule.span ℝ (Set.range lift) = ⊤)
    (U : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hU : ∀ x i, U (lift x) i = (L x i : ℝ))
    (hd : 0 < d) (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ B : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ B) :
    Flat (projFamily A L lam d) ∧ IsProper (projFamily A L lam d) ∧
    IsProper (fibreToBase A L lam d 0) ∧
    AlgebraicGeometry.IsIntegral (schemeFibre A L lam d 0) ∧
    NormalStalks (schemeFibre A L lam d 0) ∧
    HasTorusTranslations (fibreToBase A L lam d 0) (M × (Fin (r+1) → ℤ)) := by
  have hb := Cutting.Hypertoric.incomparable_of_bounded_region (fun x => lam + L x)
    lift hi U (fun i => (lam i : ℝ)) (by intro x i; rw [Pi.add_apply, Int.cast_add, hU, add_comm])
    hne hbox
  obtain ⟨p, hp⟩ := hne
  have hm : p ∈ Submodule.span ℝ (Set.range lift) := by rw [hs]; trivial
  obtain ⟨b, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  apply theorem21_proj A L lam d hb hd b.support b
  intro i
  simpa only [Finsupp.sum, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hU, add_comm] using hp i

end Cutting.Degeneration

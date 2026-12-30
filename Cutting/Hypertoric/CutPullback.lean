module

public import Cutting.Hypertoric.CutOpen
public import Cutting.Hypertoric.JointWeights
public import Cutting.Hypertoric.InvariantSections

/-!
# Restriction of functions and pullbacks to the cut charts

All four actions scale the monomials of the affine product by units.
We restrict their pullbacks using the structure sheaf. In particular the
action on the smaller open is defined for every regular function there,
before proving any extension theorem.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial Multiplicative AlgebraicGeometry PrimeSpectrum TopologicalSpace

variable {ι K Y ρ : Type*} [Fintype ι] [Field K] [AddCommGroup Y]

section Open

variable (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d : ℕ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J
local notation "U" => semistableOpen J iota lam
local notation "T" => Regular (cylinder (semistableOpen J iota lam))
abbrev CutRegular := Regular (R := (Q)[X]) (cutOpen J iota lam d)
local notation "S" => CutRegular J iota lam d
local notation "q" => Ideal.Quotient.mk (extendedIdeal J)

/-- Restrict an affine polynomial to the whole cylinder. -/
def productPolynomial : (Q)[X] →ₐ[K] T where
  __ := algebraMap (Q)[X] T
  commutes' c := (cylinderPull_base U (algebraMap K Q c)).symm

instance cutOpenAlgebra : Algebra K S :=
  ((Regular.restrict (cutOpen_le J iota lam d)).comp (algebraMap K T)).toAlgebra

def cutRestrict : T →ₐ[K] S where
  __ := Regular.restrict (cutOpen_le J iota lam d)
  commutes' _ := rfl

/-- Restriction from the affine product to the joint semistable open. -/
def cutPolynomial : (Q)[X] →ₐ[K] S :=
  (cutRestrict J iota lam d).comp (productPolynomial J iota lam)


def ScalesMonomials (F : (Q) →ₐ[K] Q) : Prop :=
  ∀ a, ∃ c : Kˣ, F (q (MvPolynomial.monomial a 1)) =
    (c : K) • q (MvPolynomial.monomial a 1)

theorem torus_scales (t : Multiplicative Y →* Kˣ) :
    ScalesMonomials J (torusPull J iota t) := by
  intro a
  refine ⟨t (ofAdd (iota (difference a))), ?_⟩
  rw [torusPull_mk, polynomialPull_monomial]
  exact map_smul (Ideal.Quotient.mkₐ K (extendedIdeal J)) _ _

theorem scales_cutMono (F : (Q) →ₐ[K] Q) (hF : ScalesMonomials J F) (b : Kˣ)
    (e : CutExponent ι) :
    ∃ c : Kˣ, linePull F.toRingHom (algebraMap K Q b) (cutMono J e) =
      (c : K) • cutMono J e := by
  obtain ⟨c, hc⟩ := hF (baseExp e)
  refine ⟨b ^ e none * c, ?_⟩
  ext j
  rw [linePull_coeff_smul, AddMonoidAlgebra.coeff_smul_apply, cutMono, coeff_monomial_apply]
  split
  · next hj => rw [hj, hc, Units.val_mul, Units.val_pow_eq_pow_val, mul_smul]
  · rw [map_zero, smul_zero, smul_zero]

private theorem restrict_comap {A : Type*} [CommRing A] {V W : Opens (PrimeSpectrum A)}
    (h : W ≤ V) (f : A →+* A)
    (hV : V.carrier ⊆ PrimeSpectrum.comap f ⁻¹' V.carrier)
    (hW : W.carrier ⊆ PrimeSpectrum.comap f ⁻¹' W.carrier) (s : Regular V) :
    StructureSheaf.comap f W W hW (Regular.restrict h s) =
      Regular.restrict h (StructureSheaf.comap f V V hV s) := by
  apply Subtype.ext
  funext x
  rfl

theorem ScalesMonomials.charts {J : Ideal (MvPolynomial ι K)} {F}
    (h : ScalesMonomials J F) (t : ι → ℤ) :
    ∃ c : Kˣ, F (chartMonomial J t) = (c : K) • chartMonomial J t :=
  h (minimalExp t)

set_option maxHeartbeats 600000 in
/-- Pullback on the joint open, with the auxiliary coordinate scaled by b. -/
def cutPull (F : (Q) →ₐ[K] Q) (hF : ScalesMonomials J F) (b : Kˣ) : S →ₐ[K] S where
  __ := StructureSheaf.comap (linePull F.toRingHom (algebraMap K Q b)) _ _
    (preserves_cutOpen J iota lam d _ (scales_cutMono J F hF b))
  commutes' c := by
    exact (restrict_comap (cutOpen_le J iota lam d) _
      (preserves_cylinder U _ _ (preserves_semistable J iota lam F hF.charts)
        (linePull_C F.toRingHom (algebraMap K Q b)))
      (preserves_cutOpen J iota lam d _ (scales_cutMono J F hF b)) (algebraMap K T c)).trans
      (congrArg (Regular.restrict (cutOpen_le J iota lam d))
        ((productPull J iota lam F hF.charts b).commutes c))

theorem cutPull_restrict (F : (Q) →ₐ[K] Q) (hF : ScalesMonomials J F) (b : Kˣ) (s : T) :
    cutPull J iota lam d F hF b (cutRestrict J iota lam d s) =
      cutRestrict J iota lam d (productPull J iota lam F hF.charts b s) :=
  restrict_comap (cutOpen_le J iota lam d) _
    (preserves_cylinder U _ _ (preserves_semistable J iota lam F hF.charts)
      (linePull_C F.toRingHom (algebraMap K Q b)))
    (preserves_cutOpen J iota lam d _ (scales_cutMono J F hF b)) s

theorem productPull_base (F : (Q) →ₐ[K] Q) (hF : ScalesMonomials J F) (b : Kˣ)
    (p : (Q)[X]) :
    productPull J iota lam F hF.charts b (productPolynomial J iota lam p) =
      productPolynomial J iota lam (linePull F.toRingHom (algebraMap K Q b) p) :=
  Regular.pull_algebraMap _
    (preserves_cylinder U _ _ (preserves_semistable J iota lam F hF.charts)
      (linePull_C F.toRingHom (algebraMap K Q b))) p

theorem cutPull_base (F : (Q) →ₐ[K] Q) (hF : ScalesMonomials J F) (b : Kˣ)
    (p : (Q)[X]) :
    cutPull J iota lam d F hF b (cutPolynomial J iota lam d p) =
      cutPolynomial J iota lam d (linePull F.toRingHom (algebraMap K Q b) p) :=
  Regular.pull_algebraMap _ (preserves_cutOpen J iota lam d _ (scales_cutMono J F hF b)) p

end Open

theorem rotation_scales (g : ρ → ι →₀ K) (c : Kˣ) :
    ScalesMonomials (momentIdeal g) (rotationPull g c) := by
  intro a
  refine ⟨c ^ rotationDegree a, ?_⟩
  rw [rotationPull_mk, polynomialRotation_monomial, Units.val_pow_eq_pow_val]
  exact map_smul (Ideal.Quotient.mkₐ K (extendedIdeal (momentIdeal g))) _ _

end Cutting.Hypertoric

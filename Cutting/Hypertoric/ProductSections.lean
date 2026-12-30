module

public import Cutting.Hypertoric.AffineLine
public import Cutting.Hypertoric.ProductPullback
public import Cutting.Hypertoric.Equivariant

/-!
# Sections on the product before cutting

In the quotient presentation of Proposition 5.1 the base open is U.
For the product we work on U × 𝔸¹ in Spec Q[y]. The reducing torus leaves
y fixed. Its pullback equation therefore holds separately on each coefficient.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial Multiplicative

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J
local notation "U" => semistableOpen J iota lam
local notation "B" => Regular (semistableOpen J iota lam)
local notation "T" => Regular (cylinder (semistableOpen J iota lam))

instance productOpenAlgebra : Algebra K T :=
  ((cylinderPull U).comp (algebraMap K B)).toAlgebra

/-- Extend a polynomial in y with regular coefficient functions to the product. -/
def polynomialSection : (B)[X] →ₐ[K] T where
  __ := cylinderMap U
  commutes' c := by
    exact cylinderMap_C U (algebraMap K B c)

/-- Pullback acting by F on the base ring and by y ↦ b y on the affine line. -/
def productPull (F : (Q) →ₐ[K] Q)
    (hF : ∀ t, ∃ c : Kˣ, F (chartMonomial J t) = (c : K) • chartMonomial J t)
    (b : K) : T →ₐ[K] T where
  __ := cylinderAction U F.toRingHom (preserves_semistable J iota lam F hF) (algebraMap K Q b)
  commutes' c := by
    exact (cylinderPull_comap U F.toRingHom _
      (preserves_semistable J iota lam F hF)
      (linePull_C F.toRingHom (algebraMap K Q b)) (algebraMap K B c)).trans
      (congrArg (cylinderPull U) ((openPull J iota lam F hF).commutes c))

theorem productPull_polynomialSection (F : (Q) →ₐ[K] Q)
    (hF : ∀ t, ∃ c : Kˣ, F (chartMonomial J t) = (c : K) • chartMonomial J t)
    (b : K) (p : (B)[X]) :
    productPull J iota lam F hF b (polynomialSection J iota lam p) =
      polynomialSection J iota lam (linePull (openPull J iota lam F hF).toRingHom
        (algebraMap K B b) p) :=
  cylinderAction_map U F.toRingHom (preserves_semistable J iota lam F hF)
    (algebraMap K Q b) p

/-- Pullback by the reducing torus before imposing the character equation. -/
def reducingProductPull (k : Multiplicative Y →* Kˣ) : T →ₐ[K] T :=
  productPull J iota lam (torusPull J iota k)
    (fun t => ⟨_, torusPull_chart J iota k t⟩) 1

/-- Product sections in the trivialisation by 1_d^m. The reducing torus
acts only on the first factor, so this space does not depend on d. -/
def productSections (m : ℕ) : Submodule K T where
  carrier := {s | ∀ k : Multiplicative Y →* Kˣ,
    reducingProductPull J iota lam k s = (k (ofAdd (m • iota lam)) : K) • s}
  zero_mem' := by intro k; rw [map_zero, smul_zero]
  add_mem' := by
    intro s t hs ht k
    rw [map_add, hs k, ht k, smul_add]
  smul_mem' := by
    intro c s hs k
    rw [map_smul, hs k, smul_comm]

variable [(extendedIdeal J).IsPrime]

theorem polynomialSection_injective : Function.Injective (polynomialSection J iota lam) :=
  cylinderMap_injective U (chartMonomial_ne_zero J lam)
    (chart_le J iota lam (positiveChart_lift iota lam))

theorem polynomialSection_surjective [Infinite K] :
    Function.Surjective (polynomialSection J iota lam) :=
  cylinderMap_surjective U K (chartMonomial_ne_zero J lam)
    (chart_le J iota lam (positiveChart_lift iota lam))

theorem mem_productSections_iff (m : ℕ) (p : (B)[X]) :
    polynomialSection J iota lam p ∈ productSections J iota lam m ↔
      ∀ j, p.coeff j ∈ descentSections J iota lam m := by
  have he (k : Multiplicative Y →* Kˣ) :
      reducingProductPull J iota lam k (polynomialSection J iota lam p) =
        polynomialSection J iota lam (linePull (reducingPull J iota lam k).toRingHom
          (algebraMap K B 1) p) :=
    productPull_polynomialSection J iota lam (torusPull J iota k)
      (fun t => ⟨_, torusPull_chart J iota k t⟩) 1 p
  constructor
  · intro h j k
    have hk := h k
    rw [he, ← map_smul (polynomialSection J iota lam)] at hk
    have hj := congrArg (fun q : (B)[X] => q.coeff j)
      (polynomialSection_injective J iota lam hk)
    rwa [linePull_coeff_smul, one_pow, one_smul, AddMonoidAlgebra.coeff_smul_apply] at hj
  · intro h k
    rw [he, ← map_smul (polynomialSection J iota lam)]
    apply congrArg
    ext j
    rw [linePull_coeff_smul, one_pow, one_smul, AddMonoidAlgebra.coeff_smul_apply]
    exact h j k

end Cutting.Hypertoric

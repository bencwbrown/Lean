module

public import Cutting.Degeneration.Pieces
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.AlgebraTower

/-!
# Base change of the pair equations

We identify the tensor product by its natural algebra map. It takes the
base-changed basis to the basis of the new pair quotient, even when some
of the right hand sides vanish after specialisation. Taking the coefficient
map to be evaluation in the parameter gives the actual affine fibre.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open scoped TensorProduct
open MvPolynomial

variable {ι σ R S : Type} [CommRing R] [CommRing S]

section Comparison

variable {J B D : Type} [CommRing B] [CommRing D] [Algebra R S] [Algebra R B]
  [Algebra S D] [Algebra R D] [IsScalarTower R S D]

/-- The tensor extension of an algebra map is invertible if it carries
one basis to the other. The index set may be infinite. -/
def extendOnBasis (b : Module.Basis J R B) (d : Module.Basis J S D)
    (g : B →ₐ[R] D) (hg : ∀ i, g (b i) = d i) :
    S ⊗[R] B ≃ₐ[S] D := by
  let h : S ⊗[R] B →ₐ[S] D :=
    Algebra.TensorProduct.lift (Algebra.ofId S D) g (fun _ _ => Commute.all _ _)
  refine AlgEquiv.ofBijective h ?_
  have he : h.toLinearMap = ((b.baseChange S).equiv d (Equiv.refl J)).toLinearMap := by
    apply (b.baseChange S).ext
    intro i
    rw [AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply,
      Module.Basis.baseChange_apply]
    change algebraMap S D 1 * g (b i) = d i
    rw [map_one, one_mul, hg]
  change Function.Bijective h.toLinearMap
  rw [he]
  exact LinearEquiv.bijective _

@[simp] theorem extendOnBasis_tmul (b : Module.Basis J R B) (d : Module.Basis J S D)
    (g : B →ₐ[R] D) (hg : ∀ i, g (b i) = d i) (a : S) (x : B) :
    extendOnBasis b d g hg (a ⊗ₜ[R] x) = a • g x :=
  (Algebra.smul_def a (g x)).symm

end Comparison

section Pair

variable {F : ι → R} {G : ι → S}

theorem pairMap_algebraMap (f : R →+* S) (hf : ∀ i, f (F i) = G i) (a : R) :
    pairMap f hf (algebraMap R (PairRing F) a) = algebraMap S (PairRing G) (f a) := by
  change pairMap f hf (Ideal.Quotient.mk (relations F) (C a)) =
    Ideal.Quotient.mk (relations G) (C (f a))
  rw [pairMap_mk, map_C]

theorem pairMap_smul (f : R →+* S) (hf : ∀ i, f (F i) = G i) (a : R) (x : PairRing F) :
    pairMap f hf (a • x) = f a • pairMap f hf x := by
  have h : a • x = algebraMap R (PairRing F) a * x := Algebra.smul_def a x
  rw [h, map_mul, pairMap_algebraMap]
  exact (Algebra.smul_def (f a) (pairMap f hf x)).symm

variable [Algebra R S] [Fintype ι]

/-- Any extension of the ring of coefficients gives precisely the pair
quotient with the new right hand sides. -/
def pairBaseChange (hf : ∀ i, algebraMap R S (F i) = G i) :
    S ⊗[R] PairRing F ≃ₐ[S] PairRing G :=
  extendOnBasis (pairBasis F) (pairBasis G)
    { pairMap (algebraMap R S) hf with
      commutes' := fun a => by
        change pairMap (algebraMap R S) hf (algebraMap R (PairRing F) a) = _
        rw [pairMap_algebraMap, ← IsScalarTower.algebraMap_apply] }
    (fun i => by
      rw [pairBasis_apply, pairBasis_apply]
      exact pairMap_p _ hf i)

@[simp] theorem pairBaseChange_tmul (hf : ∀ i, algebraMap R S (F i) = G i)
    (a : S) (x : PairRing F) :
    pairBaseChange hf (a ⊗ₜ[R] x) = a • pairMap (algebraMap R S) hf x := by
  exact (Algebra.smul_def a (pairMap (algebraMap R S) hf x)).symm

end Pair

section Polynomial

variable {F : ι → MvPolynomial σ R} {G : ι → MvPolynomial σ S}

/-- In a polynomial coefficient ring, base change on the ground ring
preserves each monomial and exponent difference. -/
theorem pairMap_monomial [Fintype ι] (f : R →+* S) (hf : ∀ i, map f (F i) = G i)
    (m : σ →₀ ℕ) (β : ι → ℤ) :
    pairMap (map f) hf (monomial m (1 : R) • p F β) = monomial m (1 : S) • p G β := by
  rw [pairMap_smul, map_monomial, map_one, pairMap_p]

variable [Algebra R S] [Fintype ι]

/-- Extend only the ground ring, leaving all the polynomial slots free. -/
def polynomialPairBaseChange (hf : ∀ i, map (algebraMap R S) (F i) = G i) :
    S ⊗[R] PairRing F ≃ₐ[S] PairRing G :=
  extendOnBasis ((basisMonomials σ R).smulTower (pairBasis F))
    ((basisMonomials σ S).smulTower (pairBasis G))
    { pairMap (map (algebraMap R S)) hf with
      commutes' := fun a => by
        change pairMap (map (algebraMap R S)) hf (algebraMap R (PairRing F) a) = _
        rw [IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (PairRing F),
          pairMap_algebraMap, algebraMap_eq, map_C,
          IsScalarTower.algebraMap_apply R (MvPolynomial σ S) (PairRing G),
          MvPolynomial.algebraMap_apply] }
    (fun i => by
      rw [Module.Basis.smulTower_apply, Module.Basis.smulTower_apply,
        coe_basisMonomials, coe_basisMonomials, pairBasis_apply, pairBasis_apply]
      exact pairMap_monomial _ hf i.1 i.2)

@[simp] theorem polynomialPairBaseChange_tmul
    (hf : ∀ i, map (algebraMap R S) (F i) = G i) (a : S) (x : PairRing F) :
    polynomialPairBaseChange hf (a ⊗ₜ[R] x) = a • pairMap (map (algebraMap R S)) hf x := by
  exact (Algebra.smul_def a (pairMap (map (algebraMap R S)) hf x)).symm

/-- Underlying linear map, with the module structure of the tensor product. -/
def polynomialPairLinear (hf : ∀ i, map (algebraMap R S) (F i) = G i) :
    S ⊗[R] PairRing F →ₗ[S] PairRing G where
  toFun x := polynomialPairBaseChange hf x
  map_add' x y := map_add (polynomialPairBaseChange hf) x y
  map_smul' a x := map_smul (polynomialPairBaseChange hf) a x

end Polynomial

section Piece

variable [Fintype ι] [Algebra R S] {n : ℕ} {F : ι → Coeff R n} {G : ι → Coeff S n}
  (hF : ∀ i, (F i).IsHomogeneous 1) (hG : ∀ i, (G i).IsHomogeneous 1)
  (β : ι → ℤ) (D : ℕ)

/-- The two specialised pieces have a common basis index. When G is the
image of F this comparison is induced by the ring map, as shown below. -/
def pieceComparison :
    S ⊗[R] ↥(piece F β D) ≃ₗ[S] ↥(piece G β D) :=
  ((pieceBasis F hF β D).baseChange S).equiv (pieceBasis G hG β D) (Equiv.refl _)

/-- The tensor comparison on each weight and degree commutes with inclusion
in the full algebra. -/
theorem pieceComparison_commutes (hf : ∀ i, map (algebraMap R S) (F i) = G i) :
    (piece G β D).subtype.comp (pieceComparison hF hG β D).toLinearMap =
    (polynomialPairLinear hf).comp ((piece F β D).subtype.baseChange S) := by
  apply ((pieceBasis F hF β D).baseChange S).ext
  intro i
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, pieceComparison, Module.Basis.equiv_apply,
    LinearMap.comp_apply, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul]
  change (pieceBasis G hG β D i).val =
    polynomialPairBaseChange hf (1 ⊗ₜ[R] (pieceBasis F hF β D i).val)
  rw [pieceBasis_apply, pieceBasis_apply, polynomialPairBaseChange_tmul, one_smul,
    standard, standard, word, word, pairMap_monomial]

theorem pieceComparison_tmul (hf : ∀ i, map (algebraMap R S) (F i) = G i)
    (a : S) (x : piece F β D) :
    (pieceComparison hF hG β D (a ⊗ₜ[R] x)).val = a • pairMap (map (algebraMap R S)) hf x.val := by
  have h := DFunLike.congr_fun (pieceComparison_commutes hF hG β D hf) (a ⊗ₜ[R] x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul] at h
  exact h.trans (polynomialPairBaseChange_tmul hf a x.val)

end Piece

section Specialisation

variable [Fintype ι] {r : ℕ} (A : ι → Fin r → R) (t : R)

@[simp] theorem specialize_monomial (m : Slots r →₀ ℕ) (β : ι → ℤ) :
    specialize A t (monomial m (1 : Polynomial R) • p (family A) β) =
      monomial m (1 : R) • p (axis A t) β := by
  unfold specialize
  exact pairMap_monomial _ _ m β

/-- The affine fibre at t, with the ground ring viewed as a polynomial
algebra module by evaluation at t. This includes the central fibre t = 0. -/
def specializationEquiv :
    letI := (Polynomial.evalRingHom t).toAlgebra
    R ⊗[Polynomial R] PairRing (family A) ≃ₐ[R] PairRing (axis A t) :=
  letI := (Polynomial.evalRingHom t).toAlgebra
  polynomialPairBaseChange (F := family A) (G := axis A t) (by
    intro i
    simp [RingHom.algebraMap_toAlgebra, family, map_axis])

@[simp] theorem specializationEquiv_tmul (a : R) (x : PairRing (family A)) :
    letI := (Polynomial.evalRingHom t).toAlgebra
    specializationEquiv A t (a ⊗ₜ[Polynomial R] x) = a • specialize A t x := by
  exact (Algebra.smul_def a (specialize A t x)).symm

@[simp] theorem specialize_word (β : ι → ℤ) (k : Slots r → ℕ) :
    specialize A t (word (family A) β k) = word (axis A t) β k :=
  specialize_monomial A t (exps k) β

/-- Formation of a fixed difference and total-degree piece commutes
with passage to any fibre. -/
def pieceSpecializationEquiv (β : ι → ℤ) (D : ℕ) :
    letI := (Polynomial.evalRingHom t).toAlgebra
    R ⊗[Polynomial R] ↥(piece (family A) β D) ≃ₗ[R] ↥(piece (axis A t) β D) :=
  letI := (Polynomial.evalRingHom t).toAlgebra
  pieceComparison (F := family A) (G := axis A t) (axis_linear _ _) (axis_linear A t) β D

@[simp] theorem pieceSpecializationEquiv_tmul (β : ι → ℤ) (D : ℕ)
    (a : R) (x : piece (family A) β D) :
    letI := (Polynomial.evalRingHom t).toAlgebra
    (pieceSpecializationEquiv A t β D (a ⊗ₜ[Polynomial R] x)).val =
      a • specialize A t x.val := by
  let _ := (Polynomial.evalRingHom t).toAlgebra
  exact pieceComparison_tmul (F := family A) (G := axis A t)
    (axis_linear _ _) (axis_linear A t) β D (by
      intro i
      simp [RingHom.algebraMap_toAlgebra, family, map_axis]) a x

end Specialisation

end Cutting.Degeneration

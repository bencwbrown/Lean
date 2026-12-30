module

public import Cutting.Degeneration.BaseChange
public import Cutting.Degeneration.Graded

/-!
# Base change of the ray algebra

Changing the ground ring of the family leaves the degree tags and all the
exponents unchanged. The induced map on the ambient algebras therefore
restricts to the ray. For injective L, the cone indexes bases on both sides
and the restricted map induces an algebra isomorphism after tensoring.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open scoped TensorProduct
open MvPolynomial

variable {ι M R S : Type} [AddCommGroup M] [CommRing R] [CommRing S]

section Change

variable [Algebra R S] {n : ℕ} {F : ι → Coeff R n} {G : ι → Coeff S n}
  (hf : ∀ i, map (algebraMap R S) (F i) = G i)

/-- Extend the ground coefficients of a pair quotient, fixing the polynomial slots. -/
def pairGroundHom : PairRing F →ₐ[R] PairRing G :=
  { pairMap (map (algebraMap R S)) hf with
    commutes' := fun a => by
      change pairMap (map (algebraMap R S)) hf (algebraMap R (PairRing F) a) = _
      rw [IsScalarTower.algebraMap_apply R (Coeff R n) (PairRing F),
        pairMap_algebraMap, algebraMap_eq, map_C,
        IsScalarTower.algebraMap_apply R (Coeff S n) (PairRing G),
        MvPolynomial.algebraMap_apply] }

/-- Apply the coefficient map at every degree, leaving the degree tag fixed. -/
def taggedGroundHom : Tagged F →ₐ[R] Tagged G :=
  AddMonoidAlgebra.mapAlgHom ℕ (pairGroundHom hf)

variable [Fintype ι] (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

@[simp] theorem pairGroundHom_word (β : ι → ℤ) (k : Fin (n+1) → ℕ) :
    pairGroundHom hf (word F β k) = word G β k :=
  pairMap_monomial _ hf (exps k) β

@[simp] theorem taggedGroundHom_term (a : labelCone L lam d n) :
    taggedGroundHom hf (term F L lam d a) = term G L lam d a := by
  simp only [taggedGroundHom, term, entry, AddMonoidAlgebra.mapAlgHom_single, pairGroundHom_word]

theorem taggedGroundHom_mem (hF : ∀ i, (F i).IsHomogeneous 1)
    {x : Tagged F} (hx : x ∈ raySpan F L lam d) :
    taggedGroundHom hf x ∈ raySpan G L lam d := by
  rw [raySpan_eq F L lam d hF] at hx
  induction hx using Submodule.span_induction with
  | mem _ hk =>
    obtain ⟨a, rfl⟩ := hk
    rw [taggedGroundHom_term]
    exact term_mem G L lam d a
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a _ _ hx => rw [map_smul]; exact Submodule.smul_of_tower_mem _ a hx

variable (hF : ∀ i, (F i).IsHomogeneous 1) (hG : ∀ i, (G i).IsHomogeneous 1)

/-- The restriction to the ray is defined even before assuming injectivity of L. -/
def rayGroundHom : ↥(ray F L lam d hF) →ₐ[R] ↥(ray G L lam d hG) where
  toFun x := ⟨taggedGroundHom hf x.val, taggedGroundHom_mem hf L lam d hF x.property⟩
  map_zero' := Subtype.ext (map_zero (taggedGroundHom hf))
  map_one' := Subtype.ext (map_one (taggedGroundHom hf))
  map_add' x y := Subtype.ext (map_add (taggedGroundHom hf) x.val y.val)
  map_mul' x y := Subtype.ext (map_mul (taggedGroundHom hf) x.val y.val)
  commutes' a := Subtype.ext ((taggedGroundHom hf).commutes a)

@[simp] theorem rayGroundHom_apply (x : ray F L lam d hF) :
    (rayGroundHom hf L lam d hF hG x).val = taggedGroundHom hf x.val := rfl

variable (hL : Function.Injective L)

@[simp] theorem rayGroundHom_basis (a : labelCone L lam d n) :
    rayGroundHom hf L lam d hF hG (rayBasis F L lam d hF hL a) =
      rayBasis G L lam d hG hL a := by
  apply Subtype.ext
  rw [rayGroundHom_apply, rayBasis_apply, rayBasis_apply, taggedGroundHom_term]

/-- Taking the ray commutes with arbitrary extension of the ground ring. -/
def rayBaseChange :
    S ⊗[R] ↥(ray F L lam d hF) ≃ₐ[S] ↥(ray G L lam d hG) :=
  extendOnBasis (R := R) (S := S) (B := ↥(ray F L lam d hF)) (D := ↥(ray G L lam d hG))
    (rayBasis F L lam d hF hL) (rayBasis G L lam d hG hL)
    (rayGroundHom hf L lam d hF hG) (rayGroundHom_basis hf L lam d hF hG hL)

@[simp] theorem rayBaseChange_tmul (a : S) (x : ray F L lam d hF) :
    rayBaseChange hf L lam d hF hG hL (a ⊗ₜ[R] x) =
      a • rayGroundHom hf L lam d hF hG x :=
  (Algebra.smul_def a (rayGroundHom hf L lam d hF hG x)).symm

theorem rayBaseChange_basis (k : labelCone L lam d n) :
    rayBaseChange hf L lam d hF hG hL (1 ⊗ₜ[R] rayBasis F L lam d hF hL k) =
      rayBasis G L lam d hG hL k := by
  rw [rayBaseChange_tmul, one_smul, rayGroundHom_basis]

end Change

section Specialisation

variable {r : ℕ} (A : ι → Fin r → R) (t : R)
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ) (hL : Function.Injective L)

theorem map_family_eval :
    letI := (Polynomial.evalRingHom t).toAlgebra
    ∀ i, map (algebraMap (Polynomial R) R) (family A i) = axis A t i := by
  simp [RingHom.algebraMap_toAlgebra, family, map_axis]

variable [Fintype ι]

/-- The fibre of the entire ray algebra at the parameter t. -/
def raySpecializationEquiv :
    letI := (Polynomial.evalRingHom t).toAlgebra
    R ⊗[Polynomial R] ↥(ray (family A) L lam d (axis_linear _ _)) ≃ₐ[R]
      ↥(ray (axis A t) L lam d (axis_linear A t)) :=
  letI := (Polynomial.evalRingHom t).toAlgebra
  rayBaseChange (F := family A) (G := axis A t) (map_family_eval A t)
    L lam d (axis_linear _ _) (axis_linear A t) hL

/-- It evaluates coefficients in the pair quotient separately at each degree. -/
@[simp] theorem raySpecializationEquiv_tmul (a : R) (x : ray (family A) L lam d (axis_linear _ _)) :
    letI := (Polynomial.evalRingHom t).toAlgebra
    (raySpecializationEquiv A t L lam d hL (a ⊗ₜ[Polynomial R] x)).val =
      a • AddMonoidAlgebra.mapRingHom ℕ (specialize A t) x.val := by
  let _ := (Polynomial.evalRingHom t).toAlgebra
  exact congrArg Subtype.val (rayBaseChange_tmul (F := family A) (G := axis A t)
    (map_family_eval A t) L lam d (axis_linear _ _) (axis_linear A t) hL a x)

@[simp] theorem raySpecializationEquiv_basis (k : labelCone L lam d (r+1)) :
    letI := (Polynomial.evalRingHom t).toAlgebra
    raySpecializationEquiv A t L lam d hL
        (1 ⊗ₜ[Polynomial R] rayBasis (family A) L lam d (axis_linear _ _) hL k) =
      rayBasis (axis A t) L lam d (axis_linear A t) hL k := by
  let _ := (Polynomial.evalRingHom t).toAlgebra
  exact rayBaseChange_basis (F := family A) (G := axis A t) (map_family_eval A t)
    L lam d (axis_linear _ _) (axis_linear A t) hL k

end Specialisation

end Cutting.Degeneration

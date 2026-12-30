module

public import Cutting.Degeneration.TorusGroupLaws
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The character lattice really is finite free

The lattice hypothesis used in the family gives an injection into a
finite product of copies of ℤ. Choosing a basis identifies the group
algebra spectrum with a split torus in Laurent coordinates.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration

/-- Finite generation and torsion freeness follow from the same injection. -/
theorem torusLattice_free {ι M : Type} [Fintype ι] [AddCommGroup M]
    (L : M →+ (ι → ℤ)) (n : ℕ) (hL : Function.Injective L) :
    ∃ k : ℕ, Nonempty ((M × (Fin n → ℤ)) ≃+ (Fin k → ℤ)) := by
  have : Module.Finite ℤ M := Module.Finite.of_injective L.toIntLinearMap hL
  have : Module.IsTorsionFree ℤ M :=
    Function.Injective.moduleIsTorsionFree L hL (fun r x => L.toIntLinearMap.map_smul r x)
  exact ⟨_, ⟨(Module.finBasis ℤ (M × (Fin n → ℤ))).equivFun.toAddEquiv⟩⟩

variable (K : Type) [CommRing K] {Λ Λ' : Type} [AddCommGroup Λ] [AddCommGroup Λ']
  (e : Λ ≃+ Λ')

/-- Change the character coordinates contravariantly on the spectrum. -/
def torusReindex : splitTorus K Λ ≅ splitTorus K Λ' :=
  Scheme.Spec.mapIso (AddMonoidAlgebra.domCongr K K e.symm).toCommRingCatIso.op

@[reassoc]
theorem torusReindex_over :
    (torusReindex K e).hom ≫ torusBase K Λ' = torusBase K Λ := by
  change Spec.map (AddMonoidAlgebra.domCongr K K e.symm).toCommRingCatIso.hom ≫
    Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext c : 2
  exact (AddMonoidAlgebra.domCongr K K e.symm).commutes c

variable {K} {W : Scheme.{0}}

theorem torusReindex_char (t : W ⟶ splitTorus K Λ) :
    evalChar (specEval (t ≫ (torusReindex K e).hom)) =
      (evalChar (specEval t)).comp e.symm.toAddMonoidHom := by
  change evalChar (specEval (t ≫ Spec.map (CommRingCat.ofHom
    (AddMonoidAlgebra.domCongr K K e.symm).toAlgHom.toRingHom))) = _
  rw [specEval_comp]
  apply AddMonoidHom.ext
  intro l
  apply Additive.toMul.injective
  apply Units.ext
  rw [evalChar_apply, RingHom.comp_apply]
  exact congrArg (specEval t)
    (AddMonoidAlgebra.domCongr_single (R := K) e.symm l (1 : K))

/-- The change of basis respects multiplication over every test scheme. -/
theorem torusReindex_mul (t u : W ⟶ splitTorus K Λ)
    (h : t ≫ torusBase K Λ = u ≫ torusBase K Λ) :
    torusProduct t u h ≫ (torusReindex K e).hom =
      torusProduct (t ≫ (torusReindex K e).hom) (u ≫ (torusReindex K e).hom)
        (by rw [Category.assoc, Category.assoc, torusReindex_over, h]) := by
  apply torusPoint_ext
  · rw [Category.assoc, torusReindex_over, torusProduct_over, torusProduct_over,
      Category.assoc, torusReindex_over]
  · rw [torusReindex_char, torusProduct_char, torusProduct_char, torusReindex_char,
      torusReindex_char]
    rfl

/-- For the cone lattice the change of coordinates gives a Laurent torus over K. -/
theorem coneTorus_split (K : Type) [CommRing K] {ι M : Type} [Fintype ι] [AddCommGroup M]
    (L : M →+ (ι → ℤ)) (n : ℕ) (hL : Function.Injective L) :
    ∃ (k : ℕ) (i : splitTorus K (M × (Fin n → ℤ)) ≅ splitTorus K (Fin k → ℤ)),
      i.hom ≫ torusBase K (Fin k → ℤ) = torusBase K (M × (Fin n → ℤ)) := by
  obtain ⟨k, ⟨j⟩⟩ := torusLattice_free L n hL
  exact ⟨k, torusReindex K j, torusReindex_over K j⟩

end Cutting.Degeneration

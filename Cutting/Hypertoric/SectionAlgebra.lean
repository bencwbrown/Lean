module

public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Assembling the section algebra

The same function can occur in several tensor degrees, even in every degree
for the trivial character. We record the degree by a formal variable X, so
the sum of the spaces E m is external. Restriction acts on each coefficient.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial

variable {K R S : Type*} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

/-- The unit and product laws for a family of spaces of sections. -/
structure SectionGrades (E : ℕ → Submodule K R) : Prop where
  one_mem : (1 : R) ∈ E 0
  mul_mem : ∀ {m n : ℕ} {x y : R}, x ∈ E m → y ∈ E n → x * y ∈ E (m + n)

variable {E : ℕ → Submodule K R} {F : ℕ → Submodule K S}

theorem SectionGrades.of_map (hE : SectionGrades E) (f : R →ₐ[K] S)
    (hmap : ∀ m, (E m).map f.toLinearMap = F m) : SectionGrades F where
  one_mem := by
    rw [← hmap]
    exact ⟨1, hE.one_mem, map_one f⟩
  mul_mem := by
    intro m n x y hx hy
    rw [← hmap] at hx hy ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, hE.mul_mem ha hb, map_mul f a b⟩

/-- The graded algebra of finite sums of terms x X^m with x in E m. -/
def sectionAlgebra (E : ℕ → Submodule K R) (hE : SectionGrades E) : Subalgebra K R[X] where
  carrier := { p | ∀ m, p.coeff m ∈ E m }
  mul_mem' hp hq m := by
    rw [coeff_mul]
    apply Submodule.sum_mem
    intro ij hij
    rw [← Finset.mem_antidiagonal.mp hij]
    exact hE.mul_mem (hp ij.1) (hq ij.2)
  one_mem' m := by
    rw [coeff_one]
    split
    · subst m
      exact hE.one_mem
    · exact (E m).zero_mem
  add_mem' hp hq m := by
    rw [coeff_add]
    exact (E m).add_mem (hp m) (hq m)
  zero_mem' _ := Submodule.zero_mem _
  algebraMap_mem' r m := by
    rw [algebraMap_apply, coeff_C]
    split
    · subst m
      rw [Algebra.algebraMap_eq_smul_one]
      exact (E 0).smul_mem r hE.one_mem
    · exact (E m).zero_mem

variable (hE : SectionGrades E) (hF : SectionGrades F)

theorem mem_sectionAlgebra_iff (p : R[X]) :
    p ∈ sectionAlgebra E hE ↔ ∀ m, p.coeff m ∈ E m := Iff.rfl

/-- A single homogeneous section with its tensor degree. -/
def sectionMonomial (m : ℕ) {x : R} (hx : x ∈ E m) : sectionAlgebra E hE :=
  ⟨monomial m x, by
    intro n
    rw [coeff_monomial, Finsupp.single_apply]
    split
    · subst n
      exact hx
    · exact (E n).zero_mem⟩

theorem sectionAlgebra_as_sum (p : sectionAlgebra E hE) :
    p = ∑ m ∈ p.val.support, sectionMonomial hE m (p.property m) := by
  apply Subtype.ext
  simpa [sectionMonomial] using p.val.as_sum_support

variable (f : R →ₐ[K] S) (hf : Function.Injective f)
    (hmap : ∀ m, (E m).map f.toLinearMap = F m)

/-- A map of functions sending each graded piece onto the corresponding piece. -/
def sectionAlgebraMap : sectionAlgebra E hE →ₐ[K] sectionAlgebra F hF :=
  ((mapAlgHom f).comp (sectionAlgebra E hE).val).codRestrict _ fun p m => by
    change ((mapAlgHom f) p.val).coeff m ∈ F m
    rw [coeff_mapAlgHom_apply, ← hmap]
    exact ⟨_, p.property m, rfl⟩

include hf in
theorem sectionAlgebraMap_bijective :
    Function.Bijective (sectionAlgebraMap hE hF f hmap) := by
  constructor
  · intro p q hpq
    exact Subtype.ext (Polynomial.map_injective f.toRingHom hf (congrArg Subtype.val hpq))
  · intro q
    change q ∈ (sectionAlgebraMap hE hF f hmap).range
    rw [sectionAlgebra_as_sum hF q]
    apply Subalgebra.sum_mem
    intro m _
    have hm : q.val.coeff m ∈ F m := q.property m
    rw [← hmap] at hm
    obtain ⟨x, hx, he⟩ := hm
    refine ⟨sectionMonomial hE m hx, Subtype.ext ?_⟩
    change (monomial m x).map f.toRingHom = monomial m (q.val.coeff m)
    rw [map_monomial]
    exact congrArg (monomial m) he

/-- Degreewise surjectivity and injectivity on functions give an algebra equivalence. -/
def sectionAlgebraEquiv : sectionAlgebra E hE ≃ₐ[K] sectionAlgebra F hF :=
  AlgEquiv.ofBijective _ (sectionAlgebraMap_bijective hE hF f hf hmap)

theorem sectionAlgebraEquiv_coeff (p : sectionAlgebra E hE) (m : ℕ) :
    (sectionAlgebraEquiv hE hF f hf hmap p).val.coeff m = f (p.val.coeff m) :=
  coeff_mapAlgHom_apply f p.val m

/-- The equivalence preserves the set of tensor degrees present in each section. -/
theorem sectionAlgebraEquiv_support (p : sectionAlgebra E hE) :
    (sectionAlgebraEquiv hE hF f hf hmap p).val.support = p.val.support :=
  support_map_of_injective p.val (f := f.toRingHom) hf

end Cutting.Hypertoric

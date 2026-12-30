module

public import Cutting.Degeneration.DegreeZero
public import Cutting.Degeneration.Central
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The tensor grading on the ray

The exponent of the tag records the tensor degree. The coefficients lie in
the pair quotient and may involve many residual weights. Tags give independent
submodules and all the prescribed generators are homogeneous. This gives the
ray an internal grading even when the weight map fails to be injective.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {ι M R : Type} [Fintype ι] [AddCommGroup M] [CommRing R] {n r : ℕ}
  (F : ι → Coeff R n) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)
  (hF : ∀ i, (F i).IsHomogeneous 1)

/-- The entire submodule carried by the tag of degree m. -/
def rayGrade (m : ℕ) : Submodule R ↥(ray F L lam d hF) where
  carrier := {x | ∃ v : PairRing F, x.val = AddMonoidAlgebra.single m v}
  zero_mem' := ⟨0, (AddMonoidAlgebra.single_zero _).symm⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    change x.val + y.val = _
    rw [hu, hv, AddMonoidAlgebra.single_add]
  smul_mem' := by
    rintro a x ⟨u, hu⟩
    refine ⟨a • u, ?_⟩
    change a • x.val = _
    rw [hu, AddMonoidAlgebra.smul_single]

theorem mem_rayGrade (m : ℕ) (x : ray F L lam d hF) :
    x ∈ rayGrade F L lam d hF m ↔
      ∃ v : PairRing F, x.val = AddMonoidAlgebra.single m v := Iff.rfl

instance rayGrade_monoid : SetLike.GradedMonoid (rayGrade F L lam d hF) where
  one_mem := ⟨1, rfl⟩
  mul_mem := by
    rintro i j x y ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u * v, ?_⟩
    change x.val * y.val = _
    rw [hu, hv, AddMonoidAlgebra.single_mul_single]

/-- Testing the m-th coefficient separates this grade from the sum of all others. -/
theorem rayGrade_independent : iSupIndep (rayGrade F L lam d hF) := by
  intro m
  let V : Submodule R ↥(ray F L lam d hF) :=
    { carrier := {x | x.val.coeff m = 0}
      zero_mem' := rfl
      add_mem' := by
        intro x y hx hy
        change x.val.coeff m + y.val.coeff m = 0
        exact (congrArg₂ (· + ·) hx hy).trans (zero_add _)
      smul_mem' := by
        intro a x hx
        change a • x.val.coeff m = 0
        exact (congrArg (a • ·) hx).trans (smul_zero _) }
  have h : (⨆ (j : ℕ) (_ : j ≠ m), rayGrade F L lam d hF j) ≤ V := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    rintro x ⟨v, hv⟩
    change x.val.coeff m = 0
    rw [hv, AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne (Ne.symm hj)
  apply Submodule.disjoint_def.mpr
  rintro x ⟨v, hv⟩ hx
  have hz : x.val.coeff m = 0 := h hx
  rw [hv, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hz
  apply Subtype.ext
  rw [hv, hz, AddMonoidAlgebra.single_zero]
  rfl

/-- Each generator belongs to the grade specified by its tag. -/
theorem rayGrade_iSup : iSup (rayGrade F L lam d hF) = ⊤ := by
  let U := iSup (rayGrade F L lam d hF)
  let inc := (ray F L lam d hF).val.toLinearMap
  have h : raySpan F L lam d ≤ U.map inc := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, x, u, hu, rfl⟩
    have hm : AddMonoidAlgebra.single m u ∈ raySpan F L lam d :=
      Submodule.subset_span ⟨m, x, u, hu, rfl⟩
    exact ⟨⟨_, hm⟩, Submodule.mem_iSup_of_mem m ⟨u, rfl⟩, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := h (show x.val ∈ raySpan F L lam d from x.property)
  exact (show y = x from Subtype.ext he) ▸ hy

instance rayGradedAlgebra : GradedAlgebra (rayGrade F L lam d hF) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (rayGrade_independent F L lam d hF) (rayGrade_iSup F L lam d hF)).gradedAlgebra

/-- If distinct residual weights are incomparable, degree zero is the ground ring. -/
theorem rayGrade_zero_bijective
    (hb : ∀ x y, (∀ i, (lam + L x) i ≤ (lam + L y) i) → x = y) :
    Function.Bijective (algebraMap R (rayGrade F L lam d hF 0)) := by
  constructor
  · intro a b hab
    have hL : Function.Injective L := by
      intro x y h
      exact hb x y (fun i => by rw [h])
    let B := rayBasis F L lam d hF hL
    have h0 : B 0 = 1 := by
      apply Subtype.ext
      rw [show B = rayBasis F L lam d hF hL from rfl, rayBasis_apply, term_zero]
      rfl
    have he : algebraMap R (ray F L lam d hF) a = algebraMap R (ray F L lam d hF) b :=
      congrArg Subtype.val hab
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← h0] at he
    have hr := congrArg (fun x => B.repr x 0) he
    simpa using hr
  · intro x
    obtain ⟨a, ha⟩ := (ray_degree_zero_iff F L lam d hF hb x.val).mp x.property
    exact ⟨a, Subtype.ext ha.symm⟩


variable (hL : Function.Injective L)

theorem rayBasis_mem_rayGrade (a : labelCone L lam d n) :
    rayBasis F L lam d hF hL a ∈ rayGrade F L lam d hF a.val.1.toNat := by
  rw [mem_rayGrade, rayBasis_apply]
  exact ⟨_, rfl⟩

/-- In the normal form basis a homogeneous element has coefficients only on
the corresponding slice of the cone. -/
theorem rayGrade_iff_repr (m : ℕ) (x : ray F L lam d hF) :
    x ∈ rayGrade F L lam d hF m ↔
      ∀ a, (rayBasis F L lam d hF hL).repr x a ≠ 0 → a.val.1.toNat = m := by
  let B := rayBasis F L lam d hF hL
  let G := rayGrade F L lam d hF
  have hm : ∀ a, B a ∈ G a.val.1.toNat := rayBasis_mem_rayGrade F L lam d hF hL
  constructor
  · intro hx a ha
    by_contra h
    have hcomp : (B.coord a).comp (GradedAlgebra.proj G m) = 0 := by
      apply B.ext
      intro j
      rw [LinearMap.comp_apply, GradedAlgebra.proj_apply, LinearMap.zero_apply]
      by_cases hj : j.val.1.toNat = m
      · have hmem : B j ∈ G m := hj ▸ hm j
        rw [DirectSum.decompose_of_mem_same G hmem, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne]
        exact fun he => h (he ▸ hj)
      · rw [DirectSum.decompose_of_mem_ne G (hm j) hj, map_zero]
    have h0 := DFunLike.congr_fun hcomp x
    rw [LinearMap.comp_apply, GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_same G hx, LinearMap.zero_apply] at h0
    exact ha h0
  · intro h
    rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Submodule.sum_mem
    intro a ha
    have he := h a (Finsupp.mem_support_iff.mp ha)
    exact Submodule.smul_mem _ _ (show B a ∈ G m from he ▸ hm a)

/-- The central equivalence preserves the tensor grading in both directions. -/
theorem centralEquiv_mem_rayGrade_iff (A : ι → Fin r → R) (hL : Function.Injective L)
    (m : ℕ) (x : AddMonoidAlgebra R (labelCone L lam d (r+1))) :
    centralEquiv L lam d A hL x ∈ rayGrade (axis A 0) L lam d (axis_linear A 0) m ↔
      ∀ a, x.coeff a ≠ 0 → a.val.1.toNat = m := by
  let B := rayBasis (axis A 0) L lam d (axis_linear A 0) hL
  have he : B.repr (centralEquiv L lam d A hL x) = x.coeff := by
    induction x using AddMonoidAlgebra.induction_on with
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, AddMonoidAlgebra.coeff_add]
    | smul c _ hx => rw [map_smul, map_smul, hx, AddMonoidAlgebra.coeff_smul]
    | of a =>
      change B.repr (labelLinear (axis A 0) L lam d (axis_linear A 0) hL
        (AddMonoidAlgebra.single a 1)) = Finsupp.single a 1
      rw [labelLinear_single]
      exact B.repr_self a
  rw [rayGrade_iff_repr _ _ _ _ _ hL, he]

end Cutting.Degeneration

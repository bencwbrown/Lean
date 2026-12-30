module

public import Cutting.Degeneration.Graded
public import Cutting.Degeneration.ProjectivePlane

/-!
# The homogeneous submodule and the projective plane example

The cone count gives the rank of the actual degree-m submodule of the
ray. Extracting the m-th coefficient in the ambient algebra shows that
only basis vectors carrying that degree are needed.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {ι M R : Type} [Fintype ι] [AddCommGroup M] [CommRing R] {n : ℕ}
  (F : ι → Coeff R n) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d m : ℕ)

/-- The homogeneous elements of tensor degree m in the ray span. -/
def tensorDegree : Submodule R (Tagged F) where
  carrier := {x | x ∈ raySpan F L lam d ∧ ∃ v, x = AddMonoidAlgebra.single m v}
  zero_mem' := ⟨Submodule.zero_mem _, 0, (AddMonoidAlgebra.single_zero _).symm⟩
  add_mem' := by
    rintro x y ⟨hx, a, rfl⟩ ⟨hy, b, rfl⟩
    exact ⟨Submodule.add_mem _ hx hy, a+b, (AddMonoidAlgebra.single_add _ _ _).symm⟩
  smul_mem' := by
    rintro c x ⟨hx, a, rfl⟩
    exact ⟨Submodule.smul_mem _ c hx, c • a, AddMonoidAlgebra.smul_single _ _ _⟩

abbrev DegreeIndex (n : ℕ) :=
  {u : M × (Fin n → ℕ) // natLabel m u.1 u.2 ∈ labelCone L lam d n}

def includeDegree (a : DegreeIndex L lam d m n) : labelCone L lam d n :=
  ⟨natLabel m a.val.1 a.val.2, a.property⟩

omit [Fintype ι] in
theorem includeDegree_injective :
    Function.Injective (includeDegree (n := n) L lam d m) := by
  intro a b h
  apply Subtype.ext
  refine Prod.ext (congrArg (fun z => z.val.2.1) h) ?_
  funext j
  exact Int.ofNat_inj.mp (congrArg (fun z => z.val.2.2 j) h)

theorem tensorDegree_eq (hF : ∀ i, (F i).IsHomogeneous 1) :
    tensorDegree F L lam d m =
      Submodule.span R (Set.range (term F L lam d ∘ includeDegree L lam d m)) := by
  apply le_antisymm
  · rintro x ⟨hx, v, hv⟩
    suffices AddMonoidAlgebra.single m (x.coeff m) ∈
        Submodule.span R (Set.range (term F L lam d ∘ includeDegree L lam d m)) by
      rw [hv, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
      exact hv.symm ▸ this
    clear hv v
    rw [raySpan_eq F L lam d hF] at hx
    induction hx using Submodule.span_induction with
    | zero =>
      change AddMonoidAlgebra.single m (0 : PairRing F) ∈ _
      rw [AddMonoidAlgebra.single_zero]
      exact Submodule.zero_mem _
    | add x y _ _ ha hb =>
      change AddMonoidAlgebra.single m (x.coeff m + y.coeff m) ∈ _
      rw [AddMonoidAlgebra.single_add]
      exact Submodule.add_mem _ ha hb
    | smul c x _ ha =>
      change AddMonoidAlgebra.single m (c • x.coeff m) ∈ _
      rw [← AddMonoidAlgebra.smul_single]
      exact Submodule.smul_mem _ c ha
    | mem _ ha =>
      obtain ⟨a, rfl⟩ := ha
      let v := labelConeEquiv L lam d n a
      have he : a.val = natLabel v.val.1 v.val.2.1 v.val.2.2 :=
        (natLabel_of_mem_labelCone L lam d a.val a.property).symm
      rw [term_nat F L lam d a he, entry, AddMonoidAlgebra.coeff_single]
      by_cases hm : v.val.1 = m
      · have h : a.val = natLabel m v.val.2.1 v.val.2.2 := by rw [← hm]; exact he
        let b : DegreeIndex L lam d m n := ⟨v.val.2, h ▸ a.property⟩
        rw [hm, Finsupp.single_eq_same]
        apply Submodule.subset_span
        refine ⟨b, ?_⟩
        rw [Function.comp_apply, term_nat F L lam d _ (m := m) (x := b.val.1) (k := b.val.2) rfl]
        rfl
      · rw [Finsupp.single_eq_of_ne (Ne.symm hm), AddMonoidAlgebra.single_zero]
        exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    refine ⟨term_mem F L lam d _, ?_⟩
    rw [Function.comp_apply, term_nat F L lam d _ (m := m) (x := a.val.1) (k := a.val.2) rfl]
    exact ⟨_, rfl⟩

def tensorDegreeBasis (hF : ∀ i, (F i).IsHomogeneous 1) (hL : Function.Injective L) :
    Module.Basis (DegreeIndex L lam d m n) R (tensorDegree F L lam d m) :=
  (Module.Basis.span ((term_independent F L lam d hL).comp _
    (includeDegree_injective L lam d m))).map
    (LinearEquiv.ofEq _ _ (tensorDegree_eq F L lam d m hF).symm)

namespace ProjectivePlane

theorem normals_injective : Function.Injective normals := by
  intro x y h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

variable [Nontrivial R] (A : Fin 3 → Fin 1 → R) (t : R)

/-- The Hilbert function on every fibre, including the central one. -/
theorem tensorDegree_rank (a d m : ℕ) :
    Module.finrank R (tensorDegree (axis A t) normals (lift a) d m) =
      (m * a + m * d + 2).choose 2 * (m * d + 2).choose 2 := by
  rw [Module.finrank_eq_nat_card_basis
    (tensorDegreeBasis (axis A t) normals (lift a) d m (axis_linear A t) normals_injective)]
  exact card_slice a d m

theorem first_degree_rank :
    Module.finrank R (tensorDegree (axis A t) normals (lift 1) 1 1) = 18 := by
  rw [tensorDegree_rank]
  decide

end ProjectivePlane

end Cutting.Degeneration

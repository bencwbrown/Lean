module

public import Cutting.Degeneration.Pieces
public import Cutting.Degeneration.Slices
public import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# The graded algebra of the ray

A tag of degree m keeps the tensor powers separate, including at d = 0.
In the tagged polynomial ring we take the span of the images of all
the prescribed (m,x) pieces. Closure under multiplication follows from
the pair relations and the drop in slack. An injective weight map L
keeps the residual labels distinct within each tensor degree.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric MvPolynomial

variable {ι M R : Type} [Fintype ι] [AddCommGroup M] [CommRing R] {n : ℕ}
  (F : ι → Coeff R n)

theorem word_mul (β γ : ι → ℤ) (k l : Fin (n+1) → ℕ) :
    word F β k * word F γ l =
      (monomial (exps k + exps l) (1 : R) *
       ∏ i, F i ^ commonExp (minimalExp β + minimalExp γ) i) • p F (β + γ) := by
  rw [word, word, smul_mul_assoc, mul_smul_comm, p_mul_p, ← mul_smul, ← mul_smul,
    monomial_mul_monomial, mul_one]

theorem standard_mul_mem (hF : ∀ i, (F i).IsHomogeneous 1)
    (β γ : ι → ℤ) (D E : ℕ) (k : BasisIndex n (slack β) D)
    (l : BasisIndex n (slack γ) E) :
    standard F β D k * standard F γ E l ∈ piece F (β + γ) (D + E) := by
  rw [standard, standard, word_mul, piece_eq_span F hF]
  refine homogeneous_mem F _ _ ((exps k.val + exps l.val).degree +
    ∑ i, commonExp (minimalExp β + minimalExp γ) i) ?_ _ ?_
  · have hc := slack_carry β γ
    have hk := k.property
    have hl := l.property
    rw [Finsupp.degree_eq_sum] at hc
    simp only [Finsupp.degree_eq_sum, add_apply, exps_apply, Finset.sum_add_distrib]
    omega
  · apply (isHomogeneous_monomial (1 : R) rfl).mul
    exact IsHomogeneous.prod _ _ _ fun i _ => by simpa using (hF i).pow (commonExp _ i)

theorem piece_mul_mem (hF : ∀ i, (F i).IsHomogeneous 1)
    {β γ : ι → ℤ} {D E : ℕ} {u v : PairRing F}
    (hu : u ∈ piece F β D) (hv : v ∈ piece F γ E) :
    u * v ∈ piece F (β + γ) (D + E) := by
  rw [piece_eq_span F hF] at hu hv
  induction hu using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul a _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx
  | mem _ hk =>
    obtain ⟨k, rfl⟩ := hk
    induction hv using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
    | mem _ hl =>
      obtain ⟨l, rfl⟩ := hl
      exact standard_mul_mem F hF β γ D E k l

abbrev Tagged := AddMonoidAlgebra (PairRing F) ℕ

variable (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

/-- Every element of one prescribed weight piece in its tensor degree. -/
def generators : Set (Tagged F) :=
  {v | ∃ (m : ℕ) (x : M) (u : PairRing F),
    u ∈ piece F (labelWeight L lam m x) (m*d) ∧ AddMonoidAlgebra.single m u = v}

def raySpan : Submodule R (Tagged F) := Submodule.span R (generators F L lam d)

theorem one_mem_ray : (1 : Tagged F) ∈ raySpan F L lam d := by
  apply Submodule.subset_span
  refine ⟨0, 0, 1, ?_, rfl⟩
  simp only [labelWeight, Nat.cast_zero, zero_smul, map_zero, add_zero, zero_mul]
  apply Submodule.subset_span
  refine ⟨0, 0, ?_, ?_, ?_⟩
  · funext i; simp [difference]
  · simp [rotationDegree]
  · simp [raw, monomial_zero']

theorem mul_mem_ray (hF : ∀ i, (F i).IsHomogeneous 1)
    {u v : Tagged F} (hu : u ∈ raySpan F L lam d) (hv : v ∈ raySpan F L lam d) :
    u * v ∈ raySpan F L lam d := by
  unfold raySpan at hu hv
  induction hu using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul a _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx
  | mem _ hk =>
    obtain ⟨m, x, u, hu, rfl⟩ := hk
    induction hv using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
    | mem _ hl =>
      obtain ⟨k, y, v, hv, rfl⟩ := hl
      rw [AddMonoidAlgebra.single_mul_single]
      apply Submodule.subset_span
      refine ⟨m+k, x+y, u*v, ?_, rfl⟩
      rw [Nat.cast_add, labelWeight_add, add_mul]
      exact piece_mul_mem F hF hu hv

/-- A concrete algebra, with multiplication inherited from the actual quotient. -/
def ray (hF : ∀ i, (F i).IsHomogeneous 1) : Subalgebra R (Tagged F) where
  carrier := raySpan F L lam d
  add_mem' := (raySpan F L lam d).add_mem
  zero_mem' := (raySpan F L lam d).zero_mem
  mul_mem' := mul_mem_ray F L lam d hF
  one_mem' := one_mem_ray F L lam d
  algebraMap_mem' a := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_ray F L lam d)

/-- Fill in the q exponent from the retained exponents and the remaining budget. -/
def complete (β : ι → ℤ) (D : ℕ) (k : Fin n → ℕ) : Fin (n+1) → ℕ :=
  Fin.cons (D - (slack β + ∑ j, k j)) k

@[simp] theorem complete_succ (β : ι → ℤ) (D : ℕ) (k : Fin n → ℕ) (j : Fin n) :
    complete β D k j.succ = k j := by simp [complete]

def entry (m : ℕ) (x : M) (k : Fin n → ℕ) : Tagged F :=
  let β := labelWeight L lam m x
  AddMonoidAlgebra.single m (word F β (complete β (m * d) k))

/-- The cone element indexes a normal form, even on the general fibre. -/
def term (a : labelCone L lam d n) : Tagged F :=
  entry F L lam d a.val.1.toNat a.val.2.1 (fun j => (a.val.2.2 j).toNat)

theorem term_nat (a : labelCone L lam d n) {m : ℕ} {x : M} {k : Fin n → ℕ}
    (ha : a.val = natLabel m x k) : term F L lam d a = entry F L lam d m x k := by
  simp [term, ha, natLabel]

theorem term_mem (a : labelCone L lam d n) :
    term F L lam d a ∈ raySpan F L lam d := by
  let w := labelConeEquiv L lam d n a
  have he : a.val = natLabel w.val.1 w.val.2.1 w.val.2.2 :=
    (natLabel_of_mem_labelCone L lam d a.val a.property).symm
  rw [term_nat F L lam d a he]
  apply Submodule.subset_span
  exact ⟨w.val.1, w.val.2.1, _, standard_mem F _ _ ((dropQ _ _ _).symm
    ⟨w.val.2.2, w.property⟩), rfl⟩

theorem raySpan_eq (hF : ∀ i, (F i).IsHomogeneous 1) :
    raySpan F L lam d = Submodule.span R (Set.range (term F L lam d)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, x, u, hu, rfl⟩
    rw [piece_eq_span F hF] at hu
    induction hu using Submodule.span_induction with
    | zero => rw [AddMonoidAlgebra.single_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb =>
      rw [AddMonoidAlgebra.single_add]
      exact Submodule.add_mem _ ha hb
    | smul a _ _ hx =>
      rw [← AddMonoidAlgebra.smul_single]
      exact Submodule.smul_mem _ a hx
    | mem _ hk =>
      obtain ⟨k, rfl⟩ := hk
      let l := dropQ _ _ _ k
      let a : labelCone L lam d n := ⟨natLabel m x l.val,
        (natLabel_mem_labelCone L lam d m x l.val).mpr l.property⟩
      apply Submodule.subset_span
      refine ⟨a, ?_⟩
      rw [term_nat F L lam d a (m := m) (x := x) (k := l.val) rfl]
      change AddMonoidAlgebra.single m
        (standard F _ _ ((dropQ _ _ _).symm (dropQ _ _ _ k))) = _
      rw [Equiv.symm_apply_apply]
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact term_mem F L lam d a

/-- The monomial basis of the ambient ring, with the degree tag. -/
def taggedBasis :
    Module.Basis (((Fin (n+1) →₀ ℕ) × (ι → ℤ)) × ℕ) R (Tagged F) :=
  (allBasis F).smulTower (AddMonoidAlgebra.basis ℕ (PairRing F))

theorem taggedBasis_apply (m : ℕ) (β : ι → ℤ) (k : Fin (n+1) → ℕ) :
    taggedBasis F ((exps k, β), m) = AddMonoidAlgebra.single m (word F β k) := by
  rw [taggedBasis, Module.Basis.smulTower_apply, AddMonoidAlgebra.basis_apply,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, allBasis_apply]
  rfl

def termIndex (a : labelCone L lam d n) :
    ((Fin (n+1) →₀ ℕ) × (ι → ℤ)) × ℕ :=
  let u := (labelConeEquiv L lam d n a).val
  let β := labelWeight L lam u.1 u.2.1
  ((exps (complete β (u.1*d) u.2.2), β), u.1)

theorem termIndex_injective (hL : Function.Injective L) :
    Function.Injective (termIndex (n := n) L lam d) := by
  intro a b hab
  apply (labelConeEquiv L lam d n).injective
  apply Subtype.ext
  let u := (labelConeEquiv L lam d n a).val
  let v := (labelConeEquiv L lam d n b).val
  have hm : u.1 = v.1 := congrArg Prod.snd hab
  have hb : labelWeight L lam u.1 u.2.1 = labelWeight L lam v.1 v.2.1 :=
    congrArg (fun x => x.1.2) hab
  have hx : u.2.1 = v.2.1 := by
    rw [labelWeight, labelWeight, hm] at hb
    exact hL (add_left_cancel hb)
  refine Prod.ext hm (Prod.ext hx ?_)
  funext j
  have hk := congrArg (fun z => z.1.1 j.succ) hab
  simpa only [termIndex, exps_apply, complete_succ] using hk

theorem term_independent (hL : Function.Injective L) :
    LinearIndependent R (term F L lam d) := by
  have he : term F L lam d = taggedBasis F ∘ termIndex L lam d := by
    funext a
    exact (taggedBasis_apply F _ _ _).symm
  rw [he]
  exact (taggedBasis F).linearIndependent.comp _ (termIndex_injective L lam d hL)

/-- The very same cone indexes a basis of the ray algebra for all linear
right hand sides. Only its multiplication depends on those forms. -/
def rayBasis (hF : ∀ i, (F i).IsHomogeneous 1) (hL : Function.Injective L) :
    Module.Basis (labelCone L lam d n) R (ray F L lam d hF) :=
  (Module.Basis.span (term_independent F L lam d hL)).map
    (LinearEquiv.ofEq _ _ (raySpan_eq F L lam d hF).symm)

theorem rayBasis_apply (hF : ∀ i, (F i).IsHomogeneous 1) (hL : Function.Injective L)
    (a : labelCone L lam d n) : (rayBasis F L lam d hF hL a).val = term F L lam d a := by
  change (((Module.Basis.span (term_independent F L lam d hL)).map
    (LinearEquiv.ofEq _ _ (raySpan_eq F L lam d hF).symm)) a).val = _
  rw [Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

theorem ray_flat (hF : ∀ i, (F i).IsHomogeneous 1) (hL : Function.Injective L) :
    Module.Flat R (ray F L lam d hF) := by
  let _ := Module.Free.of_basis (rayBasis F L lam d hF hL)
  infer_instance

end Cutting.Degeneration

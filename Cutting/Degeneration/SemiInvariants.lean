module

public import Cutting.Degeneration.PairWeights
public import Cutting.Degeneration.RayGrading
public import Cutting.Degeneration.UniversalCharacter

/-!
# Semi-invariants and the graded ray

The coefficient of a chosen character in the coaction projects onto
its eigenspace. This gives the reverse inclusion in the comparison with
the ray even when the coefficient ring is not a field.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric AddMonoidAlgebra

variable {ι M R : Type} [AddCommGroup M] [CommRing R] {n : ℕ}
  (F : ι → Coeff R n) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

/-- For every test ring, points of the first factor are exactly points
of the ambient torus in the kernel of the map dual to L. -/
def reducingPointsEquiv (S : Type) [CommRing S] :
    (((ι → ℤ) ⧸ L.range) →+ Additive Sˣ) ≃
      {g : (ι → ℤ) →+ Additive Sˣ // ∀ x, g (L x) = 0} where
  toFun g := ⟨g.comp (QuotientAddGroup.mk' L.range), fun x => by
    have h : QuotientAddGroup.mk' L.range (L x) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
    rw [AddMonoidHom.comp_apply, h, map_zero]⟩
  invFun g := QuotientAddGroup.lift L.range g.val (by
    rintro _ ⟨x, rfl⟩
    exact g.property x)
  left_inv g := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L.range a
    rfl
  right_inv g := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    rfl

theorem cuttingWeight_eq_iff (β : ι → ℤ) (D m : ℕ) :
    cuttingWeight L β D = cuttingWeight L ((m : ℤ) • lam) (m*d) ↔
      ∃ x, β = labelWeight L lam m x ∧ D = m*d := by
  rw [cuttingWeight, cuttingWeight, Prod.mk.injEq, Nat.cast_inj]
  constructor
  · rintro ⟨h, he⟩
    obtain ⟨x, hx⟩ := QuotientAddGroup.eq.mp h.symm
    refine ⟨x, ?_, he⟩
    rw [labelWeight, hx, add_neg_cancel_left]
  · rintro ⟨x, rfl, rfl⟩
    refine ⟨Eq.symm (QuotientAddGroup.eq.mpr ?_), rfl⟩
    rw [labelWeight, neg_add_cancel_left]
    exact ⟨x, rfl⟩

variable [Fintype ι] (hF : ∀ i, (F i).IsHomogeneous 1)

theorem pairCoaction_piece {β : ι → ℤ} {D : ℕ} {v : PairRing F}
    (hv : v ∈ piece F β D) :
    pairCoaction F L hF v = single (cuttingWeight L β D) v := by
  unfold piece at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e, k, rfl, rfl, rfl⟩ := h
    exact pairCoaction_raw F L hF e k
  | zero => rw [map_zero, single_zero]
  | add _ _ _ _ hu hv => rw [map_add, hu, hv, single_add]
  | smul _ _ _ hu => rw [map_smul, hu, smul_single]

/-- The character projection automatically lands in the ray after tagging. -/
theorem pairCoaction_coeff_mem (m : ℕ) (v : PairRing F) :
    single m ((pairCoaction F L hF v).coeff (cuttingWeight L ((m : ℤ) • lam) (m*d))) ∈
      raySpan F L lam d := by
  induction v using pair_raw_induction F with
  | add _ _ hu hv =>
    rw [map_add, coeff_add, add_apply, single_add]
    exact Submodule.add_mem _ hu hv
  | term e k a =>
    rw [map_smul, pairCoaction_raw, smul_single, coeff_single]
    by_cases he : cuttingWeight L (difference e) (rotationDegree e + k.degree) =
        cuttingWeight L ((m : ℤ) • lam) (m*d)
    · rw [he, Finsupp.single_eq_same, ← smul_single]
      obtain ⟨x, hx, hd⟩ := (cuttingWeight_eq_iff L lam d _ _ _).mp he
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨m, x, raw F e k,
        Submodule.subset_span ⟨e, k, hx, hd, rfl⟩, rfl⟩
    · rw [Finsupp.single_eq_of_ne (Ne.symm he), single_zero]
      exact Submodule.zero_mem _

/-- A tagged polynomial belongs to the ray exactly when its coefficient
in each tensor degree has the prescribed reducing and cutting character. -/
theorem mem_ray_iff_semiInvariant (f : Tagged F) :
    f ∈ ray F L lam d hF ↔ ∀ m : ℕ,
      pairCoaction F L hF (f.coeff m) =
        single (cuttingWeight L ((m : ℤ) • lam) (m*d)) (f.coeff m) := by
  change f ∈ raySpan F L lam d ↔ _
  constructor
  · intro hf
    unfold raySpan at hf
    induction hf using Submodule.span_induction with
    | mem _ hv =>
      obtain ⟨m, x, v, hv, rfl⟩ := hv
      intro k
      rw [coeff_single]
      by_cases he : k = m
      · subst k
        have h := (cuttingWeight_eq_iff L lam d _ _ m).mpr ⟨x, rfl, rfl⟩
        rw [Finsupp.single_eq_same, pairCoaction_piece F L hF hv, h]
      · rw [Finsupp.single_eq_of_ne he, map_zero, single_zero]
    | zero => intro; rw [coeff_zero, zero_apply, map_zero, single_zero]
    | add _ _ _ _ hu hv =>
      intro m
      rw [coeff_add, add_apply, map_add, hu m, hv m, single_add]
    | smul _ _ _ hu =>
      intro m
      rw [coeff_smul, smul_apply, map_smul, hu m, smul_single]
  · intro hf
    rw [← sum_coeff_single f, Finsupp.sum]
    refine Submodule.sum_mem _ fun m _ => ?_
    have h := pairCoaction_coeff_mem F L lam d hF m (f.coeff m)
    rw [hf, coeff_single, Finsupp.single_eq_same] at h
    exact h

theorem single_mem_ray_iff_semiInvariant (m : ℕ) (v : PairRing F) :
    single m v ∈ ray F L lam d hF ↔
      pairCoaction F L hF v = single (cuttingWeight L ((m : ℤ) • lam) (m*d)) v := by
  rw [mem_ray_iff_semiInvariant]
  constructor
  · intro h
    specialize h m
    rwa [coeff_single, Finsupp.single_eq_same] at h
  · intro h k
    rw [coeff_single]
    by_cases he : k = m
    · rwa [he, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne he, map_zero, single_zero]

/-- The eigenspace defined by the universal coaction. -/
def pairSemiInvariants (χ : cuttingCharacters L) : Submodule R (PairRing F) where
  carrier := {v | pairCoaction F L hF v = single χ v}
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero, single_zero]
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hu, hv, single_add]
  smul_mem' := by
    intro a u hu
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, hu, smul_single]

/-- The coaction definition agrees with the transformation law on points
over every test ring. The reverse implication uses the universal point. -/
theorem mem_pairSemiInvariants_iff_points (χ : cuttingCharacters L) (v : PairRing F) :
    v ∈ pairSemiInvariants F L hF χ ↔
      ∀ (S : Type) [CommRing S] (p : PairRing F →+* S)
        (g : cuttingCharacters L →+ Additive Sˣ),
        charEvaluation p g (pairCoaction F L hF v) = p v * ((g χ).toMul : S) := by
  change pairCoaction F L hF v = single χ v ↔ _
  constructor
  · intro hv S _ p g
    rw [hv, charEvaluation_single]
  · intro h
    let A := AddMonoidAlgebra (PairRing F) (cuttingCharacters L)
    let p : PairRing F →+* A := singleZeroRingHom
    let g := universalChar (PairRing F) (cuttingCharacters L)
    have he (a : A) : charEvaluation p g a = a := by
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => exact map_zero _
      | add _ _ ha hb => rw [map_add, ha, hb]
      | single l c =>
        rw [charEvaluation_single]
        change single 0 c * single l (1 : PairRing F) = _
        rw [single_mul_single, zero_add, mul_one]
    specialize h A p g
    rw [he] at h
    refine h.trans ?_
    change single 0 v * single χ (1 : PairRing F) = _
    rw [single_mul_single, zero_add, mul_one]

/-- Tagging by m identifies the semi-invariant module with the actual
homogeneous component used to construct the family by Proj. -/
def semiInvariantEquivGrade (m : ℕ) :
    pairSemiInvariants F L hF (cuttingWeight L ((m : ℤ) • lam) (m*d)) ≃ₗ[R]
      rayGrade F L lam d hF m where
  toFun v := ⟨⟨single m v.val,
    (single_mem_ray_iff_semiInvariant F L lam d hF m v.val).mpr v.property⟩, v.val, rfl⟩
  map_add' u v := Subtype.ext (Subtype.ext (single_add m u.val v.val))
  map_smul' a u := Subtype.ext (Subtype.ext (smul_single a m u.val).symm)
  invFun x := ⟨x.val.val.coeff m, (mem_ray_iff_semiInvariant F L lam d hF _).mp x.val.property m⟩
  left_inv v := by
    apply Subtype.ext
    change (single m v.val).coeff m = v.val
    rw [coeff_single, Finsupp.single_eq_same]
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change single m (x.val.val.coeff m) = x.val.val
    obtain ⟨v, hv⟩ := x.property
    rw [hv, coeff_single, Finsupp.single_eq_same]

end Cutting.Degeneration

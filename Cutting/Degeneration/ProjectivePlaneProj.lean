module

public import Cutting.Degeneration.Theorem21Proj
public import Cutting.Degeneration.TensorDegree

/-!
# The cut of the cotangent bundle of the projective plane

At a = d = 1 the first slice has 18 labels, but none can define the
interior-monomial chart. In fact the first strict label occurs in degree
three. At residual weight zero its retained exponents are both one.
-/

@[expose] public noncomputable section

open AlgebraicGeometry
namespace Cutting.Degeneration.ProjectivePlane

/-- A strict label needs two positive retained exponents and positive room
for the omitted coordinate. The empty subset inequality alone gives this bound. -/
theorem strict_degree_ge_three (p : labelCone normals (lift 1) 1 2)
    (hp : StrictLabel normals (lift 1) 1 2 p) : 3 ≤ p.val.1 := by
  have h := hp.2.2 ∅
  change 0 < p.val.1 * 1 + (∑ i ∈ (∅ : Finset (Fin 3)),
    labelWeight normals (lift 1) p.val.1 p.val.2.1 i) - ∑ j, p.val.2.2 j at h
  rw [Finset.sum_empty, Fin.sum_univ_two] at h
  have h₀ := hp.2.1 0
  have h₁ := hp.2.1 1
  omega

/-- The label of the monomial z₃³ q y s₂ in the retained coordinates. -/
theorem strict_degree_three :
    ∃ p : labelCone normals (lift 1) 1 2,
      p.val = (3, 0, fun _ => 1) ∧ StrictLabel normals (lift 1) 1 2 p := by
  let v : Label (ℤ × ℤ) 2 := (3, 0, fun _ => 1)
  have h (I : Finset (Fin 3)) : 0 < labelHalfspace normals (lift 1) 1 I v := by
    have hs : 0 ≤ ∑ i ∈ I, labelWeight normals (lift 1) 3 0 i := by
      apply Finset.sum_nonneg
      intro i _
      fin_cases i <;> simp [labelWeight, lift]
    change 0 < (3 : ℤ) * 1 + (∑ i ∈ I, labelWeight normals (lift 1) 3 0 i) -
      ∑ _ : Fin 2, (1 : ℤ)
    rw [Fin.sum_univ_two]
    omega
  have hv : v ∈ labelCone normals (lift 1) 1 2 :=
    ⟨by change (0 : ℤ) ≤ 3; decide, fun _ => zero_le_one, fun I => (h I).le⟩
  exact ⟨⟨v, hv⟩, rfl, by change (0 : ℤ) < 3; decide, fun _ => zero_lt_one, h⟩

/-- The scheme statement and the first Hilbert function value for Example 2.2. -/
theorem cut_proj {K : Type} [Field K] (A : Fin 3 → Fin 1 → K) :
    Flat (projFamily A normals (lift 1) 1) ∧ IsProper (projFamily A normals (lift 1) 1) ∧
    AlgebraicGeometry.IsIntegral (schemeFibre A normals (lift 1) 1 0) ∧
    NormalStalks (schemeFibre A normals (lift 1) 1 0) ∧
    HasTorusTranslations (fibreToBase A normals (lift 1) 1 0) ((ℤ × ℤ) × (Fin 2 → ℤ)) ∧
    ∀ t : K, Module.finrank K (tensorDegree (axis A t) normals (lift 1) 1 1) = 18 := by
  have hb : ∀ x y, (∀ i, (lift 1 + normals x) i ≤ (lift 1 + normals y) i) → x = y := by
    intro x y h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp [normals, lift] at h₀ h₁ h₂
    exact Prod.ext (by omega) (by omega)
  obtain ⟨hf, hp, _, hi, hn, ht⟩ := theorem21_proj A normals (lift 1) 1 hb zero_lt_one
    ∅ (fun _ => 0) (by intro i; fin_cases i <;> simp [lift])
  exact ⟨hf, hp, hi, hn, ht, first_degree_rank A⟩

end Cutting.Degeneration.ProjectivePlane

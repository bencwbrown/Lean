module

public import Cutting.Degeneration.RayReynolds
public import Cutting.Degeneration.RayGrading

/-!
# Testing characters on the ray by individual monomials

The ray algebra is cut out by retaining a prescribed weight in each
tag degree. Hence agreement of characters can be tested before taking
the quotient, on the monomials of just these weights.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric AddMonoidAlgebra

variable {ι M R : Type} [Fintype ι] [AddCommGroup M] [CommRing R] {n : ℕ}
  (F : ι → Coeff R n) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)
  (hF : ∀ i, (F i).IsHomogeneous 1)

theorem raw_mem_ray (m : ℕ) (b : M) (e : (ι ⊕ ι) →₀ ℕ) (k : Fin (n+1) →₀ ℕ)
    (hβ : difference e = labelWeight L lam m b) (hD : rotationDegree e + k.degree = m*d) :
    single m (raw F e k) ∈ ray F L lam d hF := by
  rw [single_mem_ray_iff_semiInvariant, pairCoaction_raw,
    (cuttingWeight_eq_iff L lam d _ _ m).mpr ⟨b, hβ, hD⟩]

theorem raw_mem_rayGrade (m : ℕ) (b : M) (e : (ι ⊕ ι) →₀ ℕ) (k : Fin (n+1) →₀ ℕ)
    (hβ : difference e = labelWeight L lam m b) (hD : rotationDegree e + k.degree = m*d) :
    ⟨single m (raw F e k), raw_mem_ray F L lam d hF m b e k hβ hD⟩ ∈
      rayGrade F L lam d hF m :=
  ⟨_, rfl⟩

theorem rayGrade_proportional (φ ψ : Tagged F →ₐ[R] R) (m : ℕ) (c : R)
    (h : ∀ (b : M) (e : (ι ⊕ ι) →₀ ℕ) (k : Fin (n+1) →₀ ℕ),
      difference e = labelWeight L lam m b → rotationDegree e + k.degree = m*d →
        φ (single m (raw F e k)) = c * ψ (single m (raw F e k)))
    (a : ray F L lam d hF) (ha : a ∈ rayGrade F L lam d hF m) :
    φ a.val = c * ψ a.val := by
  classical
  obtain ⟨v, hv⟩ := (mem_rayGrade F L lam d hF m a).mp ha
  rw [← rayProject_fixed F L lam d hF a, hv]
  clear hv
  induction v using pair_raw_induction F with
  | add x y hx hy => rw [single_add, map_add, map_add, map_add, hx, hy, mul_add]
  | term e k r =>
    rw [rayProject_single, map_smul, pairCoaction_raw, coeff_smul, smul_apply, coeff_single]
    by_cases hw : cuttingWeight L (difference e) (rotationDegree e + k.degree) =
        cuttingWeight L ((m : ℤ) • lam) (m*d)
    · obtain ⟨b, hβ, hD⟩ := (cuttingWeight_eq_iff L lam d _ _ m).mp hw
      rw [hw, Finsupp.single_eq_same, ← smul_single, map_smul, map_smul,
        h b e k hβ hD, smul_eq_mul, smul_eq_mul, mul_left_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hw), smul_zero, single_zero, map_zero, map_zero,
        mul_zero]

theorem exists_raw (φ : Tagged F →ₐ[R] R) (m : ℕ) (a : ray F L lam d hF)
    (ha : a ∈ rayGrade F L lam d hF m) (hn : φ a.val ≠ 0) :
    ∃ (b : M) (e : (ι ⊕ ι) →₀ ℕ) (k : Fin (n+1) →₀ ℕ),
      difference e = labelWeight L lam m b ∧ rotationDegree e + k.degree = m*d ∧
      φ (single m (raw F e k)) ≠ 0 := by
  by_contra! h
  apply hn
  exact (rayGrade_proportional F L lam d hF φ φ m 0
    (fun b e k hβ hD => (h b e k hβ hD).trans (zero_mul _).symm) a ha).trans (zero_mul _)

theorem ray_agree_iff_raw (φ ψ : Tagged F →ₐ[R] R) :
    (∀ x : ray F L lam d hF, φ x.val = ψ x.val) ↔
    ∀ (m : ℕ) (e : (ι ⊕ ι) →₀ ℕ) (k : Fin (n+1) →₀ ℕ),
      cuttingWeight L (difference e) (rotationDegree e + k.degree) =
        cuttingWeight L ((m : ℤ) • lam) (m*d) →
      φ (single m (raw F e k)) = ψ (single m (raw F e k)) := by
  classical
  constructor
  · intro h m e k hw
    have hm : single m (raw F e k) ∈ ray F L lam d hF := by
      rw [single_mem_ray_iff_semiInvariant, pairCoaction_raw, hw]
    exact h ⟨_, hm⟩
  intro h f
  rw [← rayProject_fixed F L lam d hF f]
  generalize f.val = v
  induction v using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single m v =>
    induction v using pair_raw_induction F with
    | add x y hx hy => rw [single_add, map_add, map_add, map_add, hx, hy]
    | term e k a =>
      rw [rayProject_single, map_smul, pairCoaction_raw, coeff_smul, smul_apply,
        coeff_single]
      by_cases hw : cuttingWeight L (difference e) (rotationDegree e + k.degree) =
          cuttingWeight L ((m : ℤ) • lam) (m*d)
      · rw [hw, Finsupp.single_eq_same, ← smul_single, map_smul, map_smul, h m e k hw]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hw), smul_zero, single_zero, map_zero, map_zero]

end Cutting.Degeneration

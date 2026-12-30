module

public import Cutting.Degeneration.MomentSupport
public import Cutting.Degeneration.PhaseExtension
import Mathlib.Tactic.Linarith

/-!
# Recovering the compact orbit from invariant monomials

Adding a large multiple of a nonnegative relation that is positive
on the whole support turns any integer relation on that support into
a nonnegative one. The monomial tests therefore detect every relation
needed to extend the coordinate phases.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration

variable {I J : Type} [Fintype I] [Fintype J]
variable {W : J → Option I → ℤ} {x y : Option I → ℂ}

omit [Fintype I] [Fintype J] in
private theorem phase_ratio (hn : ∀ i, ‖x i‖ = ‖y i‖) :
    ∃ r : Option I → Circle, ∀ i, y i = (r i : ℂ) * x i := by
  have hr (i) : ∃ a : Circle, y i = (a : ℂ) * x i := by
    by_cases h : x i = 0
    · have hy : y i = 0 := norm_eq_zero.mp (by rw [← hn,h,norm_zero])
      exact ⟨1,by simp [hy,h]⟩
    refine ⟨⟨y i / x i, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_div,← hn,div_self (norm_ne_zero_iff.mpr h)]
    exact (div_mul_cancel₀ _ h).symm
  exact Classical.axiomOfChoice hr

omit [Fintype J] in
private theorem active_relation (r : Option I → Circle)
    (hm : SameMonomials W x y) (he : ∀ i, y i = (r i : ℂ) * x i)
    (n : Option I → ℕ) (hn : Neutral W n) (hs : ∀ i, 0 < n i → x i ≠ 0) :
    ∏ i, r i ^ n i = 1 := by
  have h := hm n hn
  simp only [he,mul_pow,Finset.prod_mul_distrib] at h
  have hh := mul_right_cancel₀ (support_monomial_ne_zero hs)
    (h.symm.trans (one_mul _).symm)
  apply Circle.ext
  change Circle.coeHom (∏ i, r i ^ n i) = Circle.coeHom 1
  rw [map_prod,map_one]
  simp only [map_pow]
  exact hh

omit [Fintype J] in
private theorem signed_relation (r : Option I → Circle)
    (hm : SameMonomials W x y) (he : ∀ i, y i = (r i : ℂ) * x i)
    {n : Option I → ℕ} (hn : Neutral W n) (hs : ∀ i, 0 < n i ↔ x i ≠ 0)
    (v : Option I → ℤ) (hv : ∀ j, ∑ i, W j i * v i = 0)
    (hz : ∀ i, x i = 0 → v i = 0) : ∏ i, r i ^ v i = 1 := by
  let N : ℕ := ∑ i, (v i).natAbs
  let m := fun i => (v i + (N : ℤ) * (n i : ℤ)).toNat
  have hm' (i) : (m i : ℤ) = v i + N * (n i : ℤ) := by
    apply Int.toNat_of_nonneg
    by_cases h : x i = 0
    · rw [hz i h,zero_add]
      positivity
    have hi : (v i).natAbs ≤ N := Finset.single_le_sum
      (f := fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hp := (hs i).mpr h
    have hb : (N : ℤ) ≤ N * (n i : ℤ) := le_mul_of_one_le_right (by simp) (by omega)
    omega
  have hmW : Neutral W m := by
    intro j
    simp only [hm',mul_add,Finset.sum_add_distrib,hv,zero_add]
    simp_rw [mul_left_comm (W j _) (N : ℤ)]
    rw [← Finset.mul_sum,hn j,mul_zero]
  have hmS (i) (h : 0 < m i) : x i ≠ 0 := by
    intro h0
    have hn0 : n i = 0 := Nat.eq_zero_of_not_pos fun h => (hs i).mp h h0
    simp [m,hz i h0,hn0] at h
  have h := active_relation r hm he m hmW hmS
  have hn1 := active_relation r hm he n hn fun i => (hs i).mp
  have hu (i) : r i ^ m i = r i ^ v i * (r i ^ n i) ^ N := by
    rw [← zpow_natCast,hm',zpow_add,mul_comm (N : ℤ), zpow_mul,zpow_natCast,zpow_natCast]
  simpa only [hu,Finset.prod_mul_distrib,Finset.prod_pow,hn1,one_pow,mul_one] using h

theorem phase_separation (hx : x none ≠ 0) (hW : Balanced W x)
    (hm : SameMonomials W x y) (hn : ∀ i, ‖x i‖ = ‖y i‖) :
    ∃ u : J → Circle, ∀ i, y i = ((∏ j, u j ^ W j i : Circle) : ℂ) * x i := by
  classical
  obtain ⟨r,he⟩ := phase_ratio hn
  obtain ⟨n,hn',hs⟩ := balanced_support hx hW
  let D := fun j i => if x i = 0 then 0 else W j i
  let q := fun i => if x i = 0 then (1 : Circle) else r i
  have hq (v : Option I → ℤ) (h : ∀ j, ∑ i, D j i * v i = 0) :
      ∏ i, q i ^ v i = 1 := by
    let w := fun i => if x i = 0 then 0 else v i
    have hw (j) : ∑ i, W j i * w i = 0 := by
      rw [← h j]
      exact Finset.sum_congr rfl fun i _ => by by_cases hi : x i = 0 <;> simp [D,w,hi]
    rw [← signed_relation r hm he hn' hs w hw (fun i hi => by simp [w,hi])]
    exact Finset.prod_congr rfl fun i _ => by by_cases hi : x i = 0 <;> simp [q,w,hi]
  obtain ⟨u,hu⟩ := phase_extension D q hq
  refine ⟨u,fun i => ?_⟩
  by_cases h : x i = 0
  · simp [he i,h]
  have h' : ∏ j, u j ^ W j i = r i := by simpa [D,q,h] using hu i
  rw [h',he i]

end Cutting.Degeneration

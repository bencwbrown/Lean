module

public import Cutting.Degeneration.LocalRebalance
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Fintype.OfMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Rebalancing with redundant rows

We choose a basis of the weight rows on the ordinary coordinates.
Subtracting the original moment equation cancels the fixed tag mass,
so balancing the basis rows balances all rows. Positive rescaling
leaves every neutral monomial unchanged.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff

namespace Cutting.Degeneration

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]

private def ordinaryRow (W : J → Option I → ℤ) (j : J) (i : I) : ℝ := W j (some i)

omit [Fintype I] in
private theorem subset_active (W : J → Option I → ℤ) (x : Option I → ℂ)
    (hactive : ∀ u : J → ℝ, (∀ i : I, x (some i) ≠ 0 →
      ∑ j, u j * (W j (some i) : ℝ) = 0) → ∀ i : I, ∑ j, u j * (W j (some i) : ℝ) = 0)
    (f : B → J) (hf : LinearIndependent ℝ (ordinaryRow W ∘ f)) (u : B → ℝ)
    (hu : ∀ i : I, x (some i) ≠ 0 → ∑ k, u k * (W (f k) (some i) : ℝ) = 0) : u = 0 := by
  classical
  let v : J → ℝ := fun j => ∑ k, if f k = j then u k else 0
  have he (i : I) : ∑ j, v j * (W j (some i) : ℝ) =
      ∑ k, u k * (W (f k) (some i) : ℝ) := by
    simp only [v,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  have h := hactive v (fun i hi => (he i).trans (hu i hi))
  funext k
  refine Fintype.linearIndependent_iff.mp hf u ?_ k
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,ordinaryRow,Pi.zero_apply]
  exact (he i).symm.trans (h i)

omit [Fintype J] [Fintype B] in
private theorem basis_balances (W : J → Option I → ℤ) (x : Option I → ℂ)
    (hx : Balanced W x) (f : B → J)
    (hs : Submodule.span ℝ (Set.range (ordinaryRow W ∘ f)) =
      Submodule.span ℝ (Set.range (ordinaryRow W)))
    (y : Option I → ℂ) (hy : Balanced (W ∘ f) y) : Balanced W y := by
  let z : I → ℝ := fun i => mass y (some i) - mass x (some i)
  have hrow (j : J) : (∑ i, ordinaryRow W j i * z i = 0) ↔
      ∑ i, (W j i : ℝ) * mass y i = 0 := by
    have h := hx j
    rw [Fintype.sum_option] at h ⊢
    simp only [z,ordinaryRow,mass,mul_sub,Finset.sum_sub_distrib] at h ⊢
    constructor <;> intro h' <;> linarith
  intro j
  apply (hrow j).mp
  have hh (r : I → ℝ) (hr : r ∈ Submodule.span ℝ (Set.range (ordinaryRow W ∘ f))) :
      ∑ i, r i * z i = 0 := by
    induction hr using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨b,rfl⟩ := ha
      exact (hrow (f b)).mpr (hy b)
    | zero => simp
    | add _ _ _ _ ha hb => simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,ha,hb,add_zero]
    | smul _ _ _ ha =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,ha,mul_zero]
  apply hh
  rw [hs]
  exact Submodule.subset_span (Set.mem_range_self j)

omit [Fintype J] in
private theorem scale_neutral (W : J → Option I → ℤ) (f : B → J)
    (u : B → ℝ) (y : Option I → ℂ) :
    SameMonomials W y
      (fun i => (Real.exp (∑ k, u k * (W (f k) i : ℝ)) : ℂ) * y i) := by
  intro n hn
  have he (k : B) : ∑ i, (W (f k) i : ℝ) * (n i : ℝ) = 0 := by exact_mod_cast hn (f k)
  have hsum : ∑ i, (n i : ℝ) * (∑ k, u k * (W (f k) i : ℝ)) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← show u k * ∑ i, (W (f k) i : ℝ) * (n i : ℝ) = 0 by rw [he,mul_zero]]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_assoc _ _ _)
  simp only [mul_pow,Finset.prod_mul_distrib,← Complex.ofReal_pow,
    ← Complex.ofReal_prod,← Real.exp_natCast_mul,← Real.exp_sum,hsum,Real.exp_zero,
    Complex.ofReal_one,one_mul]

theorem local_rebalance_rows (W : J → Option I → ℤ) (x : Option I → ℂ)
    (hb : Balanced W x)
    (hactive : ∀ u : J → ℝ, (∀ i : I, x (some i) ≠ 0 →
      ∑ j, u j * (W j (some i) : ℝ) = 0) → ∀ i : I, ∑ j, u j * (W j (some i) : ℝ) = 0) :
    ∃ g : (Option I → ℂ) → (Option I → ℂ), g x = x ∧ ContDiffAt ℝ ∞ g x ∧
      ∀ᶠ y in 𝓝 x, Balanced W (g y) ∧ SameMonomials W y (g y) ∧ (y none ≠ 0 → g y none ≠ 0) := by
  obtain ⟨B,f,hf,hs,hi⟩ := exists_linearIndependent' ℝ (ordinaryRow W)
  let : Fintype B := Fintype.ofInjective f hf
  obtain ⟨a,ha,hd,he⟩ := local_rebalance (W ∘ f) x (fun b => hb (f b))
    (subset_active W x hactive f hi)
  let g := fun (y : Option I → ℂ) (i : Option I) =>
    (Real.exp (∑ b, a y b * (W (f b) i : ℝ)) : ℂ) * y i
  refine ⟨g,?_,?_,?_⟩
  · funext i
    simp [g,ha]
  · apply contDiffAt_pi.mpr
    intro i
    unfold g
    refine ContDiffAt.mul ?_ (by fun_prop)
    have hr : ContDiffAt ℝ ∞ (fun y => ∑ b, a y b * (W (f b) i : ℝ)) x :=
      ContDiffAt.sum fun b _ => (contDiffAt_pi.mp hd b).mul contDiffAt_const
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x hr.exp
  filter_upwards [he] with y hy
  exact ⟨basis_balances W x hb f hs _ hy,scale_neutral W f _ y,
    fun hn => mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hn⟩

end Cutting.Degeneration

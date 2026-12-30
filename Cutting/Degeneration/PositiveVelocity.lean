module

public import Cutting.Degeneration.PairCurve
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Velocities at a nonzero parameter with vanishing pairs

At a point where both entries of a pair vanish we keep that pair
fixed. The linearised graph equations then describe a vector space
of actual curve velocities. We realise them by taking affine paths
in the base and axis variables, solving separately in each pair and
recovering U by division by the base parameter.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The subspace where both velocity entries vanish at every zero pair. -/
def stratumVelocities (L : Axis κ →L[ℂ] (ι → ℂ)) (p : Ambient ι κ) (b : Axis κ) :
    Submodule ℝ (Ambient ι κ) where
  carrier := {X |
    (∀ i, p.2.1 i = 0 → p.2.2.1 i = 0 → X.2.1 i = 0 ∧ X.2.2.1 i = 0) ∧
    ∃ B : Axis κ, (∀ i, X.2.1 i * p.2.2.1 i + p.2.1 i * X.2.2.1 i = L B i) ∧
      ∀ j, -X.1 * b.2 j + (1 - p.1) * B.2 j = X.1 * p.2.2.2.1 j + p.1 * X.2.2.2.1 j}
  zero_mem' := by
    refine ⟨fun _ _ _ => ⟨rfl,rfl⟩, 0, ?_, ?_⟩ <;> simp
  add_mem' := by
    rintro x y ⟨hx, B, hp, hq⟩ ⟨hy, D, ht, hu⟩
    refine ⟨?_, B+D, ?_, ?_⟩
    · intro i h k
      simp [hx i h k, hy i h k]
    · intro i
      simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← hp i, ← ht i]
      ring
    · intro j
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      linear_combination hq j + hu j
  smul_mem' := by
    rintro r x ⟨hx, B, hp, hq⟩
    refine ⟨?_, (r : ℂ) • B, ?_, ?_⟩
    · intro i h k
      simp [hx i h k]
    · intro i
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul,
        smul_eq_mul, ← hp i]
      ring
    · intro j
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      linear_combination (r : ℂ) * hq j

private theorem recover_U {τ dτ b db u du : ℂ} (hτ : τ ≠ 0)
    (h : (1 - τ) * b = τ * u)
    (h' : -dτ * b + (1 - τ) * db = dτ * u + τ * du) :
    HasDerivAt (fun x : ℝ => (1 - (τ + (x : ℂ)*dτ)) * (b + (x : ℂ)*db) /
      (τ + (x : ℂ)*dτ)) du 0 := by
  have hd (z w : ℂ) : HasDerivAt (fun x : ℝ => z + (x : ℂ)*w) w 0 := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const w).const_add z
  have H := (((hd τ dτ).const_sub 1).mul (hd b db)).fun_div (hd τ dτ) (by simpa using hτ)
  simp only [Pi.mul_apply, Complex.ofReal_zero, zero_mul, add_zero] at H
  have he : ((-dτ * b + (1 - τ) * db) * τ - (1 - τ) * b * dτ) / τ ^ 2 = du := by
    rw [h', h, div_eq_iff (pow_ne_zero _ hτ)]
    ring
  rw [he] at H
  exact H

theorem stratumVelocity_realised {L : Axis κ →L[ℂ] (ι → ℂ)} {p X : Ambient ι κ} {b : Axis κ}
    (hp : products p = L b) (hu : (1 - p.1) • b.2 = p.1 • p.2.2.2.1) (ht : p.1 ≠ 0)
    (hX : X ∈ stratumVelocities L p b) : FamilyVelocity L p X := by
  obtain ⟨hx,B,hB,hV⟩ := hX
  choose a c ha hc hda hdc hac using fun i =>
    pair_velocity_curve (z := p.2.1 i) (w := p.2.2.1 i) (u := X.2.1 i) (v := X.2.2.1 i) (hx i)
  let t := fun h : ℝ => p.1 + (h : ℂ) * X.1
  let u := fun (h : ℝ) (j : κ) => (1 - t h) * (b.2 j + (h : ℂ) * B.2 j) / t h
  have ht0 : t 0 = p.1 := by simp [t]
  have hdt : HasDerivAt t X.1 0 := by
    simpa only [t, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const X.1).const_add p.1
  have hu0 : u 0 = p.2.2.2.1 := by
    funext j
    simp only [u, ht0, Complex.ofReal_zero, zero_mul, add_zero, div_eq_iff ht]
    rw [mul_comm (p.2.2.2.1 j)]
    exact congrFun hu j
  have hdu : HasDerivAt u X.2.2.2.1 0 :=
    hasDerivAt_pi.mpr fun j => recover_U ht (congrFun hu j) (hV j)
  let f : ℝ → Ambient ι κ := fun h =>
    (t h, fun i => a i h, fun i => c i h, u h, p.2.2.2.2 + h • X.2.2.2.2)
  refine ⟨f, ?_, ?_, ?_⟩
  · simp [f, ht0, hu0, ha, hc]
  · have hy : HasDerivAt (fun h : ℝ => p.2.2.2.2 + h • X.2.2.2.2) X.2.2.2.2 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const X.2.2.2.2).const_add p.2.2.2.2)
    have h₁ : HasDerivAt (fun h => fun i => a i h) X.2.1 0 := hasDerivAt_pi.mpr hda
    have h₂ : HasDerivAt (fun h => fun i => c i h) X.2.2.1 0 := hasDerivAt_pi.mpr hdc
    exact hdt.prodMk (h₁.prodMk (h₂.prodMk (hdu.prodMk hy)))
  · filter_upwards [eventually_all.mpr hac,
      hdt.continuousAt.eventually_ne (ht0.trans_ne ht)] with h hh hne
    refine ⟨b + (h : ℂ) • B, ?_, ?_⟩
    · rw [map_add, map_smul, ← hp]
      funext i
      change a i h * c i h = products p i + (h : ℂ) * L B i
      rw [← hB i]
      exact hh i
    · funext j
      change (1 - t h) * (b.2 j + (h : ℂ) * B.2 j) = t h * u h j
      exact (mul_div_cancel₀ _ hne).symm

end Cutting.Degeneration.Transport

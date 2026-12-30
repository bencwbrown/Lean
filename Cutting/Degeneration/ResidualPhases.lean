module

public import Cutting.Degeneration.EffectivePhases
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The residual torus from the integer weights

An integral splitting gives a lift of each residual phase to the
pair torus. Different lifts represent the same class modulo the
kernel. This identifies the quotient with the coordinate torus,
including its topology and its individual circle factors.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- On characters the j-th coordinate has weights W j i. -/
def phaseMap (W : σ → ι → ℤ) : (ι → Circle) →* (σ → Circle) where
  toFun r j := ∏ i, r i ^ W j i
  map_one' := by ext j : 1; simp
  map_mul' := by
    intro r s
    funext j
    simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

omit [Fintype σ] in
theorem continuous_phaseMap (W : σ → ι → ℤ) : Continuous (phaseMap W) :=
  continuous_pi fun j => continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (W j i)

omit [Fintype σ] in
theorem phaseMap_apply (W : σ → ι → ℤ) (r : ι → Circle) (j : σ) :
    phaseMap W r j = ∏ i, r i ^ W j i := rfl

omit [Fintype σ] in
theorem phaseMap_ker_closed (W : σ → ι → ℤ) :
    IsClosed ((phaseMap W).ker : Set (ι → Circle)) :=
  isClosed_eq (continuous_phaseMap W) continuous_const

def phaseSection (B : σ → ι → ℤ) : (σ → Circle) →* (ι → Circle) :=
  phaseMap (fun i j => B j i)

omit [Fintype ι] in
theorem continuous_phaseSection (B : σ → ι → ℤ) : Continuous (phaseSection B) :=
  continuous_phaseMap (fun i j => B j i)

omit [Fintype ι] in
theorem phaseSection_apply (B : σ → ι → ℤ) (t : σ → Circle) (i : ι) :
    phaseSection B t i = ∏ j, t j ^ B j i := rfl

omit [Fintype ι] in
theorem phaseSection_factor (B : σ → ι → ℤ) (k : σ) (θ : Circle) :
    phaseSection B (Hopf.factor k θ) = fun i => θ ^ B k i := by
  funext i
  rw [phaseSection_apply, Finset.prod_eq_single k]
  · simp [Hopf.factor]
  · intro j _ hj
    simp [Hopf.factor, hj]
  · simp

omit [Fintype ι] in
private theorem zpow_total (θ : Circle) (v : ι → ℤ) (s : Finset ι) :
    (∏ i ∈ s, θ ^ v i) = θ ^ (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

variable (W B : σ → ι → ℤ) [DecidableEq σ]
variable (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)

include hsplit in
theorem phaseMap_section (t : σ → Circle) : phaseMap W (phaseSection B t) = t := by
  funext j
  change (∏ i, (∏ k, t k ^ B k i) ^ W j i) = t j
  simp only [← Finset.prod_zpow, ← zpow_mul']
  rw [Finset.prod_comm]
  simp_rw [zpow_total, hsplit]
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- The residual coordinate torus is continuously and multiplicatively
equivalent to the pair torus modulo the kernel of its weight map. -/
def residualPhases : (σ → Circle) ≃ₜ* ((ι → Circle) ⧸ (phaseMap W).ker) where
  toMulEquiv := (QuotientGroup.quotientKerEquivOfRightInverse (phaseMap W)
    (phaseSection B) (phaseMap_section W B hsplit)).symm
  continuous_toFun := QuotientGroup.continuous_mk.comp (continuous_phaseSection B)
  continuous_invFun := (QuotientGroup.isQuotientMap_mk (phaseMap W).ker).continuous_iff.mpr
    (continuous_phaseMap W)

theorem residualPhases_apply (t : σ → Circle) :
    residualPhases W B hsplit t = QuotientGroup.mk (phaseSection B t) := rfl

theorem residualPhases_symm_mk (r : ι → Circle) :
    (residualPhases W B hsplit).symm (QuotientGroup.mk r) = phaseMap W r := rfl

theorem residualPhases_factor (k : σ) (θ : Circle) :
    residualPhases W B hsplit (Hopf.factor k θ) =
      QuotientGroup.mk (fun i => θ ^ B k i) := by
  rw [residualPhases_apply, phaseSection_factor]

end Cutting.Degeneration.Transport

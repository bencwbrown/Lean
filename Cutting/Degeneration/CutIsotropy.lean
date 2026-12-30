module

public import Cutting.Degeneration.RotationRegular

/-!
# Infinitesimal stabilisers on the original cut

A stabilising infinitesimal generator (r,c) annihilates the differential
of the real moment map by the diagonal weight formulas. Since r belongs
to the Lie algebra of K, the pairing descends modulo the residual weights.
Surjectivity then makes it vanish on every target velocity.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι]
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {d : ℝ}

private theorem vanishing_weight_dot {a : ℝ} {z : ℂ} (h : (a : ℂ) * z = 0) (v : ℂ) :
    a * dot z v = 0 := by
  rcases mul_eq_zero.mp h with ha | hz
  · rw [Complex.ofReal_eq_zero.mp ha, zero_mul]
  · simp [hz, dot]

/-- The Lie algebra of the stabiliser in the compact group forming the
cut is zero at every representative. Finite isotropy is allowed. -/
theorem CombinedCutRegular.isotropy (h : CombinedCutRegular U lam d)
    {p : ((ι → ℂ) × (ι → ℂ)) × ℂ}
    (hp : combinedCutMoment U p = ((U.range.mkQ (fun i => (lam i : ℝ)), 0, 0), d))
    {r : ι → ℝ} {c : ℝ} (hr : ∀ x, ∑ i, r i * U x i = 0)
    (hz : ∀ i, (r i : ℂ) * p.1.1 i = 0)
    (hw : ∀ i, ((c - r i : ℝ) : ℂ) * p.1.2 i = 0)
    (hy : (c : ℂ) * p.2 = 0) : r = 0 ∧ c = 0 := by
  classical
  have hval (a : ι → ℝ) (b : ℝ) : (∑ i, r i * a i) + c * b = 0 := by
    obtain ⟨v, hv⟩ := h p hp ((U.range.mkQ a, 0, 0), b)
    rw [combinedCutMoment_fderiv, hyperMoment_fderiv, fibreRotationMoment_fderiv,
      coordMoment_dot] at hv
    obtain ⟨hm, hb⟩ := Prod.mk.inj hv
    obtain ⟨x, hx⟩ := (Submodule.Quotient.eq U.range).mp (congrArg Prod.fst hm)
    have hpair := hr x
    rw [hx] at hpair
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hpair
    rw [← hpair, ← hb, mul_add, vanishing_weight_dot hy, add_zero, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [vanishing_weight_dot (hz i), zero_sub, neg_add_eq_sub, ← sub_mul]
    exact vanishing_weight_dot (hw i) _
  exact ⟨funext fun i => by simpa [Pi.single_apply] using hval (Pi.single i 1) 0,
    by simpa using hval 0 1⟩

end Cutting.Degeneration.Transport

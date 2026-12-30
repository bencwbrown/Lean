module

public import Cutting.Degeneration.FiniteStabiliser
public import Cutting.Degeneration.OriginalCutLevel

/-!
# Finite stabilisers on every fibre

The cutting coordinate and all transverse entries have the same
cutting weight. Replace them by one coordinate with their total moment.
The resulting point lies on the original cut level. Any phase fixing
the old entries fixes the new one, so its stabiliser is finite too.
The argument works for a complex parameter, including zero.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ κ : Type} [Fintype ι] [Fintype σ] [Fintype κ]
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {d : ℝ}
variable {L : Axis κ →L[ℂ] (ι → ℂ)}

/-- Finiteness for the actual rotations occurring in the cut setoid,
with no restriction on the parameter or the residual value. -/
theorem CombinedCutRegular.finite_family_stabiliser (h : CombinedCutRegular U lam d)
    (W : σ → ι → ℤ) (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
    (e : (σ → ℂ) ≃ₗ[ℂ] Axis κ)
    (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (U v i : ℂ))
    {p : Ambient ι κ} (hp : p ∈ family L)
    (hb : balance p ∈ affineBalances U lam) (hd : amount p = d) :
    Set.Finite {g : (ι → Circle) × Circle | g.1 ∈ (phaseMap W).ker ∧
      rotateAmbient κ (fun i => g.1 i) g.2 g.2 p = p} := by
  let a := coordMoment p.2.2.2.2 + ∑ j, coordMoment (p.2.2.2.1 j)
  have ha : 0 ≤ a := add_nonneg (coordMoment_nonneg _) (Finset.sum_nonneg fun _ _ =>
    coordMoment_nonneg _)
  let q := ((p.2.1, p.2.2.1), coreEntry a)
  have hq : combinedCutMoment U q = ((U.range.mkQ (fun i => (lam i : ℝ)), 0, 0), d) := by
    obtain ⟨b, hprod, _⟩ := hp
    refine Prod.ext ((hyperMoment_level_iff e he lam p).mpr ⟨hb, b, hprod⟩) ?_
    change fibreRotationMoment (p.2.1, p.2.2.1) + coordMoment (coreEntry a) = d
    rw [coreEntry_moment, max_eq_right ha]
    simpa [amount, fibreRotationMoment, a, add_assoc] using hd
  have hf : Set.Finite (cutStabiliser W q : Set ((ι → Circle) × Circle)) :=
    Set.finite_coe_iff.mp (h.finite_stabiliser W hw hq)
  refine hf.subset ?_
  rintro ⟨r, γ⟩ ⟨hr, hfix⟩
  change rotateAmbient κ (fun i => r i) γ γ p = p at hfix
  refine ⟨hr, fun i hi => ?_, fun i hi => ?_, fun hy => ?_⟩
  · have hz : (r i : ℂ) * p.2.1 i = p.2.1 i :=
      congrArg (fun b : Ambient ι κ => b.2.1 i) hfix
    exact Circle.ext (mul_right_cancel₀ hi (hz.trans (one_mul _).symm))
  · have hw' : (γ : ℂ) / r i * p.2.2.1 i = p.2.2.1 i :=
      congrArg (fun b : Ambient ι κ => b.2.2.1 i) hfix
    have heq : (γ : ℂ) / r i = 1 := mul_right_cancel₀ hi (hw'.trans (one_mul _).symm)
    exact Circle.ext (by simpa using ((div_eq_iff (Circle.coe_ne_zero _)).mp heq).symm)
  · change coreEntry a ≠ 0 at hy
    change γ = 1
    by_contra hn
    have hy' : p.2.2.2.2 = 0 := by
      by_contra hny
      have hm : (γ : ℂ) * p.2.2.2.2 = p.2.2.2.2 :=
        congrArg (fun b : Ambient ι κ => b.2.2.2.2) hfix
      exact hn (Circle.ext (mul_right_cancel₀ hny (hm.trans (one_mul _).symm)))
    have ht (j : κ) : p.2.2.2.1 j = 0 := by
      by_contra hnt
      have hm : (γ : ℂ) * p.2.2.2.1 j = p.2.2.2.1 j :=
        congrArg (fun b : Ambient ι κ => b.2.2.2.1 j) hfix
      exact hn (Circle.ext (mul_right_cancel₀ hnt (hm.trans (one_mul _).symm)))
    exact hy (coreEntry_zero (by simp [a, hy', ht, coordMoment_zero]))

theorem CombinedCutRegular.finite_cut_stabiliser (h : CombinedCutRegular U lam d)
    (W : σ → ι → ℤ) (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
    (e : (σ → ℂ) ≃ₗ[ℂ] Axis κ)
    (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (U v i : ℂ))
    {t : ℝ} {p : Ambient ι κ} (hp : p ∈ cutLocus L (affineBalances U lam) d t) :
    Set.Finite {g : (ι → Circle) × Circle | g.1 ∈ (phaseMap W).ker ∧
      rotateAmbient κ (fun i => g.1 i) g.2 g.2 p = p} :=
  h.finite_family_stabiliser W hw e he hp.1.1.1 hp.2 hp.1.1.2.2

end Cutting.Degeneration.Transport

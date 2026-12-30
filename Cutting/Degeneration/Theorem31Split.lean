module

public import Cutting.Degeneration.DenseHamiltonian

/-!
# Theorem 3.1 in the split cut model

The input rank condition is tested on the original product moment
equations in z,w. The integral matrix B lifts the residual coordinate
circles. We retain the compact quotient presentation throughout and
test smoothness and the two-form on smooth families of representatives.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι σ : Type} [Fintype ι] [Nonempty ι] [Fintype σ] [DecidableEq σ] {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The affine arrangement, split family and integral torus data give
one map with the full polytope as image. The same map transports all
regular reductions and gives the Hamiltonian system on the dense open
set. The natural-number cutting level matches the weight calculation. -/
theorem theorem31_split
    (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) (d : ℕ) (hd : 0 < d)
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ C : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ C)
    (hnormal : ∀ i, ∃ v, U v i ≠ 0)
    (W B : σ → ι → ℤ) (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
    (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {c : ι → ℂ}
    (hL : Function.Injective L) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
    {π : (ι → ℂ) →L[ℂ] E} (hπ : Function.Surjective π)
    (hker : LinearMap.ker π.toLinearMap = LinearMap.range L.toLinearMap)
    (hrank : ∀ z w : ι → ℂ, productMoment π (z,w) = 0 →
      (fun i => coordMoment (z i) - coordMoment (w i)) ∈ affineBalances U lam →
      (∑ i, coordMoment (w i)) ≤ (d : ℝ) →
      Function.Surjective (fderiv ℂ (productMoment π) (z,w))) :
    let A := affineBalances U lam
    let K := (phaseMap W).ker
    let hU := affineBalances_injective U lam hne hbox
    ∃ F, ∃ H : CutFlow L A d F,
      (∀ t ∈ Ioc (0 : ℝ) 1, ∃ e : cutLocus L A d 1 ≃ₜ cutLocus L A d t,
        ∀ x, (e x).val = F t x) ∧
      Function.Surjective (H.toCentral hL haxis hc) ∧
      ∃ f : CutOrbit L A d 1 K → CutOrbit L A d 0 K,
        CutTransport hL haxis hc K H f ∧
        Continuous (splitMoments lam hU f) ∧
        range (splitMoments lam hU f) = cutPolytope U lam d (n+1) ∧
        (∀ ℓ ∈ A, ∀ h : RegularLevel ℓ d, RegularIntegrable hL h haxis hc) ∧
        (∃ g : regularCut L A d 1 K ≃ₜ regularCut L A d 0 K, ∀ x, (g x).val = f x.val) ∧
        ∃ e : sourceInterior f ≃ₜ centralOpenOrbit L A d K,
          (∀ x, (e x).val = f x.val) ∧ DenseHamiltonian hL hU B hsplit e := by
  intro A K hU
  have hA := affineBalances_compact U lam (d : ℝ) hne hbox
  have hr := (wallRank_iff_product hπ hker A (d : ℝ)).mpr hrank
  have hv := affineBalances_regular U lam (Nat.cast_pos.mpr hd) hne hnormal
  obtain ⟨F,H,ht,ho,f,hf⟩ := cut_transport hL hA hr haxis hc K
  obtain ⟨e,he⟩ := hf.interior_homeomorph hA hr
  have hm := hf.polytope lam hU
  have hu := cutFlow_unique hL hA hr
  exact ⟨F,H,ht,ho,f,hf,hm.1,hm.2,fun _ _ h => regularIntegrableSystem hL h haxis hc,
    ⟨H.regularCutHomeo hL hu haxis hc hA K hf.continuous hf.represents,fun _ => rfl⟩,
    e,he,hf.denseHamiltonian B hw hsplit e he hU hA hr hv⟩

end Cutting.Degeneration.Transport

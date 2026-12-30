module

public import Cutting.Degeneration.Theorem31Split
public import Cutting.Degeneration.ArrangementRank

/-!
# Specialisation to a simple integral arrangement

The same normals describe the real balances, the complex equations and
the quotient torus. Generation of the lattice supplies the splitting
one coordinate vector at a time. Simplicity supplies the wall ranks.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι σ : Type} [Fintype ι] [Nonempty ι] [Fintype σ] [DecidableEq σ] {n : ℕ}

/-- Here n counts the transverse coordinates. The residual torus has
n+1 circles, and the auxiliary and transverse circles give n+1 more. -/
theorem theorem31_arrangement
    (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) (d : ℕ) (hd : 0 < d)
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ C : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ C)
    (hnormal : ∀ i, ∃ v, U v i ≠ 0)
    (W : σ → ι → ℤ) (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
    (hgen : ∀ u : σ → ℤ, ∃ b : ι → ℤ, ∀ j, ∑ i, W j i * b i = u j)
    (hs : ∀ x : σ → ℝ, LinearIndependent ℝ
      (fun i : {i // U x i + (lam i : ℝ) = 0} => (LinearMap.proj i.val).comp U))
    (L : Axis (Fin n) →L[ℂ] (ι → ℂ))
    (e₀ : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n))
    (he₀ : ∀ v : σ → ℝ, ∀ i, L (e₀ (fun j => (v j : ℂ))) i = (U v i : ℂ))
    (hc : ∀ i, L (1,0) i ≠ 0) :
    let A := affineBalances U lam
    let K := (phaseMap W).ker
    let hU := affineBalances_injective U lam hne hbox
    Fintype.card σ = n+1 ∧
    ∃ hL : Function.Injective L, ∃ B : σ → ι → ℤ,
    ∃ hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0,
    ∃ F, ∃ H : CutFlow L A d F,
      (∀ t ∈ Ioc (0 : ℝ) 1, ∃ e : cutLocus L A d 1 ≃ₜ cutLocus L A d t,
        ∀ x, (e x).val = F t x) ∧
      Function.Surjective (H.toCentral hL rfl hc) ∧
      ∃ f : CutOrbit L A d 1 K → CutOrbit L A d 0 K,
        CutTransport hL rfl hc K H f ∧
        Continuous (splitMoments lam hU f) ∧
        range (splitMoments lam hU f) = cutPolytope U lam d (n+1) ∧
        (∀ ℓ ∈ A, ∀ h : RegularLevel ℓ d, RegularIntegrable hL h rfl hc) ∧
        (∃ g : regularCut L A d 1 K ≃ₜ regularCut L A d 0 K, ∀ x, (g x).val = f x.val) ∧
        ∃ e : sourceInterior f ≃ₜ centralOpenOrbit L A d K,
          (∀ x, (e x).val = f x.val) ∧ DenseHamiltonian hL hU B hsplit e := by
  intro A K hU
  have hL := arrangement_injective hU e₀ he₀
  choose B hb using fun k : σ => hgen (fun j => if j = k then 1 else 0)
  have hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0 := fun j k => hb k j
  refine ⟨arrangement_dimension e₀,hL,B,hsplit,?_⟩
  have haxis : L (1,0) = L (1,0) := rfl
  have hA := affineBalances_compact U lam (d : ℝ) hne hbox
  have hr := arrangement_wallRank U lam (d : ℝ) e₀ he₀ hs
  have hv := affineBalances_regular U lam (Nat.cast_pos.mpr hd) hne hnormal
  obtain ⟨F,H,ht,ho,f,hf⟩ := cut_transport hL hA hr haxis hc K
  obtain ⟨e,he⟩ := hf.interior_homeomorph hA hr
  have hm := hf.polytope lam hU
  have hu := cutFlow_unique hL hA hr
  exact ⟨F,H,ht,ho,f,hf,hm.1,hm.2,fun _ _ h => regularIntegrableSystem hL h haxis hc,
    ⟨H.regularCutHomeo hL hu haxis hc hA K hf.continuous hf.represents,fun _ => rfl⟩,
    e,he,hf.denseHamiltonian B hw hsplit e he hU hA hr hv⟩

end Cutting.Degeneration.Transport

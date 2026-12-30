module

public import Cutting.Degeneration.AffineBalances
public import Cutting.Degeneration.CutTransport
public import Cutting.Degeneration.RegularPolytope

/-!
# The full weight polytope, read on the source quotient

Undo the affine balance map and put the auxiliary moment first.
Injectivity makes the recovered label independent of the linear
extension we use. Surjectivity of transport includes every face.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι σ : Type} [Fintype ι] {n : ℕ}
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} (lam : ι → ℤ) (hU : Function.Injective U)

def residualLabel (lam : ι → ℤ) (hU : Function.Injective U) (ℓ : ι → ℝ) : σ → ℝ :=
  (U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hU)).choose
    (ℓ - fun i => (lam i : ℝ))

omit [Fintype ι] in
theorem residualLabel_apply (x : σ → ℝ) :
    residualLabel lam hU (fun i => U x i + (lam i : ℝ)) = x := by
  have he : (fun i => U x i + (lam i : ℝ)) - (fun i => (lam i : ℝ)) = U x := by
    ext i
    simp
  rw [residualLabel,he]
  exact DFunLike.congr_fun (U.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hU)).choose_spec x

theorem residualLabel_continuous : Continuous (residualLabel lam hU) := by
  exact (U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hU)).choose
    |>.continuous_of_finiteDimensional |>.comp (continuous_id.sub continuous_const)

def polytopeCoordinates (p : (ι → ℝ) × (Option (Fin n) → ℝ)) :
    (σ → ℝ) × (Fin (n+1) → ℝ) :=
  (residualLabel lam hU p.1, fun j => p.2 (finSuccEquiv n j))

theorem continuous_polytopeCoordinates : Continuous (polytopeCoordinates (n := n) lam hU) :=
  ((residualLabel_continuous lam hU).comp continuous_fst).prodMk
    (continuous_pi fun j => (continuous_apply (finSuccEquiv n j)).comp continuous_snd)

theorem polytopeCoordinates_image (d : ℕ) :
    polytopeCoordinates (n := n) lam hU ''
      {p | p.1 ∈ affineBalances U lam ∧
        p.2 ∈ momentSimplex (Option (Fin n)) ((d : ℝ) - realSlack p.1)} =
      cutPolytope U lam d (n+1) := by
  have h (x : σ → ℝ) (m : Option (Fin n) → ℝ) :
      m ∈ momentSimplex _ ((d : ℝ) - realSlack (fun i => U x i + (lam i : ℝ))) ↔
        (x,fun j => m (finSuccEquiv n j)) ∈ cutPolytope U lam d (n+1) := by
    simp only [momentSimplex, cutPolytope, mem_ofPred_eq, le_sub_iff_add_le', Equiv.sum_comp]
    exact and_congr (finSuccEquiv n).surjective.forall Iff.rfl
  ext p
  constructor
  · rintro ⟨⟨ℓ,m⟩,⟨⟨x,hx⟩,hm⟩,rfl⟩
    change (fun i => U x i + (lam i : ℝ)) = ℓ at hx
    subst ℓ
    simp only [polytopeCoordinates,residualLabel_apply]
    exact (h x m).mp hm
  · intro hp
    let m := fun j => p.2 ((finSuccEquiv n).symm j)
    have hm : (fun j => m (finSuccEquiv n j)) = p.2 := by funext j; simp [m]
    refine ⟨(fun i => U p.1 i + (lam i : ℝ),m),⟨⟨p.1,rfl⟩,(h p.1 m).mpr ?_⟩,?_⟩
    · rwa [hm]
    · exact Prod.ext (residualLabel_apply lam hU p.1) hm

variable [Nonempty ι] {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {d : ℕ} {c : ι → ℂ}
variable {hL : Function.Injective L} {haxis : L (1,0) = c} {hc : ∀ i, c i ≠ 0}
variable {K : Subgroup (ι → Circle)}
variable {F : ℝ → cutLocus L (affineBalances U lam) d 1 → Ambient ι (Fin n)}
variable {H : CutFlow L (affineBalances U lam) d F}
variable {f : CutOrbit L (affineBalances U lam) d 1 K → CutOrbit L (affineBalances U lam) d 0 K}

/-- The continuous map on the source cut has exactly the polytope
of the Veronese calculation, without any regularity filter. -/
theorem CutTransport.polytope (h : CutTransport hL haxis hc K H f) :
    Continuous (polytopeCoordinates lam hU ∘ (cutMomentMap L (affineBalances U lam) d K ∘ f)) ∧
    range (polytopeCoordinates lam hU ∘ (cutMomentMap L (affineBalances U lam) d K ∘ f)) =
      cutPolytope U lam d (n+1) := by
  refine ⟨(continuous_polytopeCoordinates lam hU).comp h.moments,?_⟩
  rw [range_comp,h.image,polytopeCoordinates_image]

theorem CutTransport.veronese_iff (h : CutTransport hL haxis hc K H f)
    {M : Type} [AddCommGroup M] (B : M →+ (ι → ℤ))
    (lift : M → σ → ℝ) (hlift : ∀ x i, U (lift x) i = (B x i : ℝ))
    (R : Type) [CommRing R] [Nontrivial R] (N : ℕ) (hN : 0 < N)
    (m : ℕ) (hm : 0 < m) (v : torusLattice M (n+1)) :
    veroneseWeight B lam d (n+1) R N hN m v ↔
      ((↑(m*N) : ℝ)⁻¹ • lift v.1, fun j => (v.2 j : ℝ) / ↑(m*N)) ∈
        range (polytopeCoordinates lam hU ∘ (cutMomentMap L (affineBalances U lam) d K ∘ f)) := by
  rw [(h.polytope lam hU).2]
  exact veroneseWeight_iff_cutPolytope B lam d (n+1) R N hN m v lift U hlift hm

end Cutting.Degeneration.Transport

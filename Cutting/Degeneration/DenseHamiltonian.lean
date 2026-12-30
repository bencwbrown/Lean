module

public import Cutting.Degeneration.MomentGenerators
public import Cutting.Degeneration.SourceTorus
public import Cutting.Degeneration.RegularTurnForm
public import Cutting.Degeneration.InteriorSourceSection

/-!
# The dense open Hamiltonian system in the split quotient

The quotient carries the action. Smoothness and two-form identities
are expressed in representatives upstairs. All pullback tests allow
the balance to vary in the affine slice. Independence is witnessed by
a smooth local right inverse through every representative.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Nonempty ι] [Fintype σ] [DecidableEq σ] {n : ℕ}
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ}
variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {d : ℝ} {c : ι → ℂ}
variable {hL : Function.Injective L} {haxis : L (1,0) = c} {hc : ∀ i, c i ≠ 0}
variable {W : σ → ι → ℤ} (B : σ → ι → ℤ)
variable (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
  (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
variable {F : ℝ → cutLocus L (affineBalances U lam) d 1 → Ambient ι (Fin n)}
variable {H : CutFlow L (affineBalances U lam) d F}
variable {f : CutOrbit L (affineBalances U lam) d 1 (phaseMap W).ker →
  CutOrbit L (affineBalances U lam) d 0 (phaseMap W).ker}
variable (h : CutTransport hL haxis hc (phaseMap W).ker H f)

variable (e : sourceInterior f ≃ₜ centralOpenOrbit L (affineBalances U lam) d (phaseMap W).ker)
  (he : ∀ x, (e x).val = f x.val)

def splitMoments (lam : ι → ℤ) (hU : Function.Injective U)
    (f : CutOrbit L (affineBalances U lam) d 1 (phaseMap W).ker →
      CutOrbit L (affineBalances U lam) d 0 (phaseMap W).ker) :=
  polytopeCoordinates lam hU ∘ (cutMomentMap L (affineBalances U lam) d (phaseMap W).ker ∘ f)

/-- The same source action and the same moment map occur in all clauses.
The generator curves use the period-one convention. -/
structure DenseHamiltonian (hL : Function.Injective L) (hU : Function.Injective U)
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (e : sourceInterior f ≃ₜ centralOpenOrbit L (affineBalances U lam) d (phaseMap W).ker) :
    Prop where
  open_set : IsOpen (sourceInterior f)
  dense : Dense (sourceInterior f)
  action : Continuous (fun z : ((σ → Circle) × (Option (Fin n) → Circle)) × sourceInterior f =>
    sourceTorus B hsplit e z.1 z.2)
  one : ∀ x, sourceTorus B hsplit e 1 x = x
  mul : ∀ θ φ x, sourceTorus B hsplit e (θ * φ) x =
    sourceTorus B hsplit e θ (sourceTorus B hsplit e φ x)
  free : ∀ θ x, sourceTorus B hsplit e θ x = x ↔ θ = 1
  invariant : ∀ θ x, splitMoments lam hU f (sourceTorus B hsplit e θ x).val =
    splitMoments lam hU f x.val
  phases : ∀ θ x, sourceTorus B hsplit e θ x =
    sourceTurn e (QuotientGroup.mk (phaseSection B θ.1),θ.2) x
  lift : ∀ (θ : CentralPhases ι (Fin n)) (x : regularLocus L d 1)
    (hx : balance x.val ∈ affineBalances U lam)
    (ho : cutMk (phaseMap W).ker (regularRep x hx) ∈ sourceInterior f),
    (sourceTurn e (QuotientGroup.mk θ.1,θ.2) ⟨_,ho⟩).val =
      cutMk (phaseMap W).ker (regularRep (regularTurn hL d θ x)
        ((regularTurn_balance hL d θ x).symm ▸ hx))
  smooth : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : E → CentralPhases ι (Fin n)) (g : E → regularLocus L d 1) (x : E),
    (∀ i, ContDiffAt ℝ ∞ (fun y => ((θ y).1 i : ℂ)) x) →
    (∀ j, ContDiffAt ℝ ∞ (fun y => ((θ y).2 j : ℂ)) x) →
    ContDiffAt ℝ ∞ (fun y => (g y).val) x →
    ContDiffAt ℝ ∞ (fun y => (regularTurn hL d (θ y) (g y)).val) x
  symplectic : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : CentralPhases ι (Fin n)) (g : E → regularLocus L d 1) (x : E),
    ContDiffAt ℝ ∞ (fun y => (g y).val) x →
    PreservesPullbackAt (regularTurnHomeomorph hL d θ) g x
  independent : ∀ (x : cutLocus L (affineBalances U lam) d 1),
    cutMk (phaseMap W).ker x ∈ sourceInterior f →
    let M := splitMoments lam hU f ∘ cutMk (phaseMap W).ker
    ∃ g : ((σ → ℝ) × (Fin (n+1) → ℝ)) → cutLocus L (affineBalances U lam) d 1,
      g (M x) = x ∧ ∀ᶠ t in 𝓝 (M x), ContDiffAt ℝ ∞ (fun u => (g u).val) t ∧ M (g t) = t
  residual : ∀ k t x,
    let θ := centralTime (κ := Fin n) (fun i => (B k i : ℝ)) 0 t
    sourceTorus B hsplit e (Hopf.factor k (Circle.exp (2 * Real.pi * t)),1) x =
      sourceTurn e (QuotientGroup.mk θ.1,θ.2) x
  tail : ∀ (k : Option (Fin n)) t x,
    let θ := centralTime (ι := ι) 0 (fun i => if i = k then 1 else 0) t
    sourceTorus B hsplit e (1,Hopf.factor k (Circle.exp (2 * Real.pi * t))) x =
      sourceTurn e (QuotientGroup.mk θ.1,θ.2) x
  velocity : ∀ x r a, HasDerivAt (fun t => (regularTurn hL d (centralTime r a t) x).val)
    (sourceVelocity hL d x r a) 0
  contraction : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → regularLocus L d 1) (ha : ∀ y, balance (g y).val ∈ affineBalances U lam)
    (x : E), ContDiffAt ℝ ∞ (fun y => (g y).val) x →
    let p := fun y => (g y).val
    let M := fun y => splitMoments lam hU f (cutMk (phaseMap W).ker (regularRep (g y) (ha y)))
    ContDiffAt ℝ ∞ M x ∧ ∀ v : E,
      (∀ k : σ, flatForm ι (Fin n) ![fderiv ℝ p x v,
        sourceVelocity hL d (g x) (fun i => (B k i : ℝ)) 0] = (fderiv ℝ M x v).1 k) ∧
      (∀ j : Fin (n+1), flatForm ι (Fin n) ![fderiv ℝ p x v,
        sourceVelocity hL d (g x) 0 (fun l => if l = finSuccEquiv n j then 1 else 0)] =
          (fderiv ℝ M x v).2 j)
  commute : ∀ x r a s b, flatForm ι (Fin n)
    ![sourceVelocity hL d x r a,sourceVelocity hL d x s b] = 0

include h he hw in
theorem CutTransport.denseHamiltonian (hU : Function.Injective U)
    (hA : IsCompact (affineBalances U lam ∩ {ℓ | Cutting.Hypertoric.realSlack ℓ ≤ d}))
    (hr : WallRank L (affineBalances U lam ∩ {ℓ | Cutting.Hypertoric.realSlack ℓ ≤ d}))
    (hreg : ∃ ℓ ∈ affineBalances U lam, RegularLevel ℓ d) :
    DenseHamiltonian hL hU B hsplit e where
  open_set := h.sourceInterior_open
  dense := h.sourceInterior_dense hA hr (affineBalances_convex U lam) hreg
  action := continuous_sourceTorus B hsplit e
  one := sourceTorus_one B hsplit e
  mul := sourceTorus_mul B hsplit e
  free := sourceTorus_free B hsplit e
  invariant θ x := congrArg (polytopeCoordinates lam hU)
    (sourceTurn_moments e he (residualPhases W B hsplit θ.1,θ.2) x)
  phases := sourceTorus_mk B hsplit e
  lift := h.representative_turn e he
  smooth _ _ _ θ g _ hr ha hg := regularTurn_smooth hL d θ g hr ha hg
  symplectic _ _ _ θ g _ hg := regularTurn_pullback hL d θ g hg
  independent x hx := h.polytope_section lam hU x ((h.sourceInterior_mk x).mp hx)
  residual := sourceTorus_residual B hsplit e
  tail := sourceTorus_tail B hsplit e
  velocity := sourceVelocity_deriv hL d
  contraction _ _ _ g ha _ hg := h.generators B hw hsplit hU g ha hg
  commute := source_isotropic hL d

end Cutting.Degeneration.Transport

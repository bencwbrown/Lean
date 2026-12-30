module

public import Cutting.Degeneration.DenseHamiltonian
public import Cutting.Degeneration.RegularCut

/-!
# Moment generator pairings along lifts of regular plots

A lift to the cut level that is regular at the base point remains
regular in a neighbourhood. Applying the contraction identity there
allows the lift to meet singular levels elsewhere.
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

set_option maxHeartbeats 850000

def momentProjection (k : σ ⊕ Fin (n+1)) :
    ((σ → ℝ) × (Fin (n+1) → ℝ)) →L[ℝ] ℝ :=
  match k with
  | .inl i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  | .inr j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)

def generatorR (B : σ → ι → ℤ) (k : σ ⊕ Fin (n+1)) : ι → ℝ :=
  match k with
  | .inl j => fun i => (B j i : ℝ)
  | .inr _ => 0

def generatorTail (k : σ ⊕ Fin (n+1)) : Option (Fin n) → ℝ :=
  match k with
  | .inl _ => 0
  | .inr j => fun l => if l = finSuccEquiv n j then 1 else 0

include h hw hsplit in
theorem CutTransport.plot_generators (hU : Function.Injective U)
    (p : E → cutLocus L (affineBalances U lam) d 1)
    (hp : ContDiffAt ℝ ∞ (fun y => (p y).val) x)
    (hr : RegularLevel (balance (p x).val) d) :
    let M := splitMoments lam hU f ∘ cutMk (phaseMap W).ker ∘ p
    let a : regularLocus L d 1 := ⟨(p x).val,(p x).property.1,hr⟩
    ContDiffAt ℝ ∞ M x ∧ ∀ v : E,
      (∀ k : σ, flatForm ι (Fin n) ![fderiv ℝ (fun y => (p y).val) x v,
        sourceVelocity hL d a (fun i => (B k i : ℝ)) 0] = (fderiv ℝ M x v).1 k) ∧
      (∀ j : Fin (n+1), flatForm ι (Fin n) ![fderiv ℝ (fun y => (p y).val) x v,
        sourceVelocity hL d a 0 (fun l => if l = finSuccEquiv n j then 1 else 0)] =
          (fderiv ℝ M x v).2 j) := by
  classical
  intro M a
  let K := (phaseMap W).ker
  have hc' : ContinuousAt p x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hp.continuousAt
  have he : ∀ᶠ y in 𝓝 x, RegularLevel (balance (p y).val) d :=
    ((continuous_cutMk K).continuousAt.comp hc').eventually
      ((isOpen_regularCut L (affineBalances U lam) d 1 K).eventually_mem
        (show cutMk K (p x) ∈ regularCut L (affineBalances U lam) d 1 K from hr))
  let g (y : E) : regularLocus L d 1 :=
    if hy : RegularLevel (balance (p y).val) d then ⟨(p y).val,(p y).property.1,hy⟩ else a
  have ha (y : E) : balance (g y).val ∈ affineBalances U lam := by
    unfold g
    split
    · exact (p y).property.2
    exact (p x).property.2
  have hg : (fun y => (g y).val) =ᶠ[𝓝 x] fun y => (p y).val :=
    he.mono fun y hy => by simp only [g,dite_eq_left hy]
  have hga : g x = a := Subtype.ext hg.self_of_nhds
  let N := fun y => splitMoments lam hU f (cutMk K (regularRep (g y) (ha y)))
  have hMN : N =ᶠ[𝓝 x] M := by
    filter_upwards [hg] with y hy
    exact congrArg (splitMoments lam hU f ∘ cutMk K) (Subtype.ext hy)
  obtain ⟨hs,hgen⟩ := h.generators B hw hsplit hU g ha (hp.congr_of_eventuallyEq hg)
  refine ⟨hs.congr_of_eventuallyEq hMN.symm,fun v => ?_⟩
  rw [← hg.fderiv_eq (𝕜 := ℝ),← hMN.fderiv_eq (𝕜 := ℝ),← hga]
  exact hgen v

include h hw hsplit in
theorem CutTransport.moment_pairing (hU : Function.Injective U)
    (p : E → cutLocus L (affineBalances U lam) d 1)
    (hp : ContDiffAt ℝ ∞ (fun y => (p y).val) x)
    (hr : RegularLevel (balance (p x).val) d) (k : σ ⊕ Fin (n+1)) :
    let M := momentProjection k ∘ splitMoments lam hU f ∘ cutMk (phaseMap W).ker ∘ p
    let a : regularLocus L d 1 := ⟨(p x).val,(p x).property.1,hr⟩
    ContDiffAt ℝ ∞ M x ∧ ∀ v : E, flatForm ι (Fin n) ![fderiv ℝ (fun y => (p y).val) x v,
      sourceVelocity hL d a (generatorR B k) (generatorTail k)] = fderiv ℝ M x v := by
  intro M a
  obtain ⟨hs,hgen⟩ := h.plot_generators B hw hsplit hU p hp hr
  refine ⟨(momentProjection k).contDiff.contDiffAt.comp x hs,fun v => ?_⟩
  have hd := (momentProjection k).hasFDerivAt.comp x
    (hs.differentiableAt (by simp)).hasFDerivAt
  unfold M
  rw [hd.fderiv]
  cases k with
  | inl i => exact (hgen v).1 i
  | inr j => exact (hgen v).2 j

end Cutting.Degeneration.Transport

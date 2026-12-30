module

public import Cutting.Degeneration.SourceContraction
public import Cutting.Degeneration.SourceRepresentatives
public import Cutting.Degeneration.ResidualPairing
public import Cutting.Degeneration.ResidualPhases

/-!
# Contraction with the actual residual and tail coordinates

A residual circle lifts through the integral splitting B. The resulting
weighted sum of balance differentials is exactly the differential of
one residual label. The other circles use the order of the polytope,
with the auxiliary coordinate first.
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

include h hw hsplit in
theorem CutTransport.generators (hU : Function.Injective U)
    (g : E → regularLocus L d 1) (ha : ∀ y, balance (g y).val ∈ affineBalances U lam)
    (hg : ContDiffAt ℝ ∞ (fun y => (g y).val) x) :
    let p := fun y => (g y).val
    let M := fun y => polytopeCoordinates lam hU
      (cutMomentMap L (affineBalances U lam) d (phaseMap W).ker
        (f (cutMk _ (regularRep (g y) (ha y)))))
    ContDiffAt ℝ ∞ M x ∧ ∀ v : E,
      (∀ k : σ, flatForm ι (Fin n) ![fderiv ℝ p x v,
        sourceVelocity hL d (g x) (fun i => (B k i : ℝ)) 0] = (fderiv ℝ M x v).1 k) ∧
      (∀ j : Fin (n+1), flatForm ι (Fin n) ![fderiv ℝ p x v,
        sourceVelocity hL d (g x) 0 (fun l => if l = finSuccEquiv n j then 1 else 0)] =
          (fderiv ℝ M x v).2 j) := by
  intro p M
  let m := commonMoments hL d ∘ g
  let b := fun y => (m y).1
  let tail := fun y j => (m y).2 (finSuccEquiv n j)
  have hm : ContDiffAt ℝ ∞ m x := commonMoments_smooth hL d g hg
  have ht : ContDiffAt ℝ ∞ tail x :=
    contDiffAt_pi.mpr fun j => contDiffAt_pi.mp hm.snd (finSuccEquiv n j)
  have hb : ContDiffAt ℝ ∞ (residualLabel lam hU ∘ b) x :=
    (residualLabel_smooth lam hU).contDiffAt.comp x hm.fst
  have he : M = fun y => (residualLabel lam hU (b y),tail y) := by
    funext y
    unfold M
    rw [h.representative_moments]
    rfl
  rw [he]
  have hd := (hm.differentiableAt (by simp)).hasFDerivAt
  have hD := (hb.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_pi.mpr
    fun j => hasFDerivAt_pi'.mp hd.snd (finSuccEquiv n j))
  refine ⟨hb.prodMk ht,fun v => ⟨fun k => ?_,fun j => ?_⟩⟩
  · have hq := residual_pairing U lam hU W B hw hsplit b hd.fst.differentiableAt ha v k
    have he' : fderiv ℝ b x = (ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ m x) :=
      hd.fst.fderiv
    rw [he'] at hq
    erw [hD.fderiv]
    rw [source_contraction hL d g hg v]
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
    exact hq
  · erw [hD.fderiv]
    rw [source_contraction hL d g hg v]
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,ite_mul,one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl

end Cutting.Degeneration.Transport

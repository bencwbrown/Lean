module

public import Cutting.Degeneration.HopfHermitian
public import Cutting.Degeneration.TransportFlat
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# The first reduction of the joint level at zero

The coordinates remaining after quotienting the pair circles are
the product coordinate q, the auxiliary coordinate y and the transverse
coordinates U. Differentiating a parametrisation of the full level
gives genuine tangent lifts of each pair, even where q vanishes.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {ℓ : ι → ℝ} {c : ι → ℂ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

private theorem pairTangent_at {z w q : E → ℂ} {dz dw dq : E →L[ℝ] ℂ}
    {l : ℝ} {a : ℂ} (hz : HasFDerivAt z dz x) (hw : HasFDerivAt w dw x)
    (hq : HasFDerivAt q dq x)
    (hm : ∀ᶠ y in 𝓝 x, coordMoment (z y) - coordMoment (w y) = l)
    (hp : ∀ᶠ y in 𝓝 x, z y * w y = a * q y) (u : E) :
    PairTangent (z x) (w x) a (dq u) (dz u) (dw u) := by
  have hd := coordMoment_contDiff.differentiable (by simp)
  have h := ((hd _).hasFDerivAt.comp x hz).sub ((hd _).hasFDerivAt.comp x hw)
  have he := DFunLike.congr_fun (h.unique
    ((hasFDerivAt_const l x).congr_of_eventuallyEq hm)) u
  change fderiv ℝ coordMoment (z x) (dz u) - fderiv ℝ coordMoment (w x) (dw u) = 0 at he
  rw [coordMoment_fderiv, coordMoment_fderiv] at he
  refine ⟨sub_eq_zero.mp he, ?_⟩
  rw [add_comm]
  exact DFunLike.congr_fun ((hz.mul hw).unique ((hq.const_mul a).congr_of_eventuallyEq hp)) u

private theorem pairSum_at (hl : ∀ i, ℓ i ≠ 0)
    {a X Y : Ambient ι κ} {b P Q : Hopf.V (Option κ)}
    (hm : balance a = ℓ) (hp : ∀ i, a.2.1 i * a.2.2.1 i = c i * b.1)
    (hX : ∀ i, PairTangent (a.2.1 i) (a.2.2.1 i) (c i) P.1 (X.2.1 i) (X.2.2.1 i))
    (hY : ∀ i, PairTangent (a.2.1 i) (a.2.2.1 i) (c i) Q.1 (Y.2.1 i) (Y.2.2.1 i))
    (ht : X.1 = 0) (hx : P.2 none = X.2.2.2.2) (hy : Q.2 none = Y.2.2.2.2)
    (hu : ∀ j, P.2 (some j) = X.2.2.2.1 j) (hv : ∀ j, Q.2 (some j) = Y.2.2.2.1 j) :
    flatForm ι κ ![X, Y] =
      productPlaneForm (Option κ) (centralPairForm ℓ c) b ![P, Q] := by
  have he := reducedForm_lifts (z := a.2.1) (w := a.2.2.1) hl
    (fun i => congrFun hm i) hp ![P.1, Q.1]
    (fun i => ![X.2.1 i, Y.2.1 i]) (fun i => ![X.2.2.1 i, Y.2.2.1 i])
    (fun i => Fin.forall_fin_two.mpr ⟨hX i, hY i⟩)
  rw [flatForm_apply, ht, show planeDet 0 Y.1 = 0 by simp [planeDet], zero_add,
    centralPairForm_eq hl c]
  simp only [productPlaneForm, add_apply, sum_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, standardForm_apply, reducedForm_apply]
  change _ = reducedForm ℓ c b.1 ![P.1, Q.1] +
    ∑ j : Option κ, (2 * Real.pi)⁻¹ * planeDet (P.2 j) (Q.2 j)
  rw [← he, Fintype.sum_option, hx, hy]
  simp only [hu, hv, standardForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Equality of the two pullbacks on every smooth parametrisation
of the central level. In the tuple of surviving coordinates the
index none records y and the indices some j record U. -/
theorem joint_pairing {f : E → Ambient ι κ} {g : E → Hopf.V (Option κ)}
    (hl : ∀ i, ℓ i ≠ 0) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (ht : ∀ᶠ y in 𝓝 x, (f y).1 = 0) (hm : ∀ᶠ y in 𝓝 x, balance (f y) = ℓ)
    (hp : ∀ᶠ y in 𝓝 x, ∀ i, (f y).2.1 i * (f y).2.2.1 i = c i * (g y).1)
    (hy : ∀ᶠ y in 𝓝 x, (g y).2 none = (f y).2.2.2.2)
    (hu : ∀ᶠ y in 𝓝 x, ∀ j, (g y).2 (some j) = (f y).2.2.2.1 j)
    (u v : E) :
    flatForm ι κ ![fderiv ℝ f x u, fderiv ℝ f x v] =
      productPlaneForm (Option κ) (centralPairForm ℓ c) (g x)
        ![fderiv ℝ g x u, fderiv ℝ g x v] := by
  have h := (hf.differentiableAt (by simp)).hasFDerivAt
  have h' := (hg.differentiableAt (by simp)).hasFDerivAt
  have hz := hasFDerivAt_pi'.mp h.snd.fst
  have hw := hasFDerivAt_pi'.mp h.snd.snd.fst
  have hi := hasFDerivAt_pi'.mp h'.snd
  have hj := hasFDerivAt_pi'.mp h.snd.snd.snd.fst
  have hpair (w : E) (i : ι) := pairTangent_at (l := ℓ i) (a := c i)
    (hz i) (hw i) h'.fst (hm.mono fun _ e => congrFun e i) (hp.mono fun _ e => e i) w
  have h₀ := h.fst.unique ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq ht)
  have h₁ := (hi none).unique (h.snd.snd.snd.snd.congr_of_eventuallyEq hy)
  have h₂ (j : κ) := (hi (some j)).unique ((hj j).congr_of_eventuallyEq (hu.mono fun _ e => e j))
  exact pairSum_at hl hm.self_of_nhds hp.self_of_nhds (hpair u) (hpair v)
    (DFunLike.congr_fun h₀ u) (DFunLike.congr_fun h₁ u) (DFunLike.congr_fun h₁ v)
    (fun j => DFunLike.congr_fun (h₂ j) u) (fun j => DFunLike.congr_fun (h₂ j) v)

end Cutting.Degeneration.Transport

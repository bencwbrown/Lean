module

public import Cutting.Degeneration.GraphPlane
public import Cutting.Degeneration.CutRadical
public import Cutting.Degeneration.RegularComparison
public import Cutting.Degeneration.TransportPullback

/-!
# Nondegeneracy on the regular locus

A single smooth moment-level plot at a given representative
realises every tangent vector, including directions which change
the residual balance. The kernel of its pulled back Proj form
consists exactly of vectors mapping into the gauge plane.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {lam : ι → ℤ} {W : σ → ι → ℤ}
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {d t : ℝ} {p v : Ambient ι κ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem cut_plot_tangent (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : V → cutLocus L (affineBalances U lam) d t) (x : V)
    (hq : DifferentiableAt ℝ (fun y => (q y).val) x) (u : V) :
    ReducedTangent L W (q x).val (fderiv ℝ (fun y => (q y).val) x u) := by
  refine ⟨familyVelocity_of_fderiv hq
    (Eventually.of_forall fun y => (q y).property.1.1.1) u,?_,?_⟩
  · exact DFunLike.congr_fun (hq.hasFDerivAt.fst.unique
      ((hasFDerivAt_const (t : ℂ) x).congr_of_eventuallyEq
        (Eventually.of_forall fun y => (q y).property.1.2))) u
  rintro _ ⟨r,c,hr,rfl⟩
  exact cut_vertical hw q hq r hr c u

variable [DecidableEq σ]

theorem full_cut_plot (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L) (a : cutLocus L (affineBalances U lam) d t)
    (hr : RegularLevel (balance a.val) d) :
    let S := graphPlane U L (graphLift hL a.val)
    ∃ q : S → cutLocus L (affineBalances U lam) d t, q 0 = a ∧
      ContDiffAt ℝ ∞ (fun y => (q y).val) 0 ∧
      ∀ v, ReducedTangent L W a.val v ↔ ∃ u : S, fderiv ℝ (fun y => (q y).val) 0 u = v := by
  intro S
  obtain ⟨q,hq,hs,hd⟩ := graphPlane_plot hL a hr
  refine ⟨q,hq,hs,fun v => ⟨fun hv => ?_,?_⟩⟩
  · obtain ⟨ha,hb⟩ := gauge_annihilator (p := a.val) (v := v) hw B hsplit
      (fun r c hr' => hv.2.2 _ ⟨r,c,hr',rfl⟩)
    obtain ⟨V,hV⟩ := graphPlane_mem hL hv.1 hv.2.1 ha hb
    exact ⟨V,(hd V).trans hV⟩
  rintro ⟨u,rfl⟩
  have hu := cut_plot_tangent hw q 0 (hs.differentiableAt (by simp)) u
  rwa [hq] at hu

section Proj

variable {n : ℕ} {L' : Axis (Fin n) →L[ℂ] (ι → ℂ)} {A : ι → Fin n → ℂ}
  {c : ι → ℂ} {R : (ι → ℂ) →L[ℂ] Axis (Fin n)}
  {H : CutFrame L' A c R} {d' : ℕ}
  {M : Type} [AddCommGroup M] {D : M →+ (ι → ℤ)} {E : Set (ι → ℝ)}
  {K : Subgroup (ι → Circle)}

/-- Nondegeneracy modulo the infinitesimal compact action, witnessed
on a plot carrying all tangent vectors at a. -/
def NondegenerateAt (W : σ → ι → ℤ) (e : FibreComparison H D lam d' E K t)
    (a : cutLocus L' E d' t) : Prop :=
  ∃ S : Submodule ℝ (Graph ι (Fin n)), ∃ q : S → cutLocus L' E d' t,
    q 0 = a ∧ ContDiffAt ℝ ∞ (fun y => (q y).val) 0 ∧
    SmoothCutAt (e.projEval ∘ q) 0 ∧
    (∀ v, ReducedTangent L' W a.val v ↔ ∃ u : S, fderiv ℝ (fun y => (q y).val) 0 u = v) ∧
    ∀ u : S, (∀ v : S, quotientForm e.projEval (e.projEval ∘ q) 0 ![u,v] = 0) ↔
      fderiv ℝ (fun y => (q y).val) 0 u ∈ gaugePlane W a.val

theorem nondegenerate_proj (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L')
    (e : FibreComparison H D lam d' (affineBalances U lam) (phaseMap W).ker t)
    (a : cutLocus L' (affineBalances U lam) d' t) (hr : RegularLevel (balance a.val) d') :
    NondegenerateAt W e a := by
  obtain ⟨q,hq,hs,hd⟩ := full_cut_plot hw B hsplit hL a hr
  let S := graphPlane U L' (graphLift hL a.val)
  let f := cutMk (phaseMap W).ker ∘ q
  have he : e.projEval ∘ q = e.proj ∘ f := funext fun y => (e.proj_mk _).symm
  have hf : ∀ᶠ y in 𝓝 (0 : S), cutMk (phaseMap W).ker (q y) = f y := Eventually.of_forall fun _ => rfl
  refine ⟨S,q,hq,hs,by rw [he]; exact e.smooth_proj ⟨q,hs,hf⟩,hd,fun u => ?_⟩
  have hr' : RegularLevel (balance (q 0).val) d' := by rwa [hq]
  have hq' : ∀ᶠ y in 𝓝 (0 : S), e.projEval (q y) = (e.projEval ∘ q) y :=
    Eventually.of_forall fun _ => rfl
  rw [quotientForm_eq hw e.projEval_eq hr' (hs.differentiableAt (by simp)) hq']
  let P := fderiv ℝ (fun y => (q y).val) 0
  have ht (v : S) : ReducedTangent L' W a.val (P v) := (hd _).mpr ⟨v,rfl⟩
  rw [← cut_radical hL hr a.property.1 (ht u)]
  simp only [liftForm_apply]
  constructor
  · intro h v hv
    obtain ⟨w,rfl⟩ := (hd v).mp hv
    exact h w
  exact fun h v => h _ (ht v)

end Proj

end Cutting.Degeneration.Transport

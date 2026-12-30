module

public import Cutting.Degeneration.MomentDifferential
public import Cutting.Degeneration.ChartOnto
public import Cutting.Degeneration.VelocityTangent

/-!
# Commutation on the whole regular locus

Use a plot whose velocities account for the entire linearised level.
Its projection has surjective differential. In particular the contraction
identity on this plot determines a Hamiltonian vector uniquely.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff Manifold
open Manifold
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
variable {f : CutOrbit L (affineBalances U lam) d 1 (MonoidHom.ker (phaseMap W)) →
  CutOrbit L (affineBalances U lam) d 0 (MonoidHom.ker (phaseMap W))}
variable (h : CutTransport hL haxis hc (MonoidHom.ker (phaseMap W)) H f)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

local notation "Y" => regularCut L (affineBalances U lam) d 1 (MonoidHom.ker (phaseMap W))
local notation "𝓥" => 𝓘(ℝ,V)
local notation "𝓚" => (MonoidHom.ker (phaseMap W))

variable (hU : Function.Injective U)

variable [FiniteDimensional ℝ V]
  (hv : Module.finrank ℝ V = 2 * (Fintype.card σ + Fintype.card (Fin n) + 1))

include h hw hsplit hv in
theorem CutTransport.moment_bracket (J : OrbitAtlas (cutMk 𝓚) Y V)
    (hs : SymplecticAtlas J) (i j : σ ⊕ Fin (n+1)) (x : Y) :
    letI := J.charts
    letI : IsManifold 𝓥 ∞ Y := J.manifold
    hs.intrinsic.bracket (regularComponent lam hU f i) (regularComponent lam hU f j) x = 0 := by
  let _ := J.charts
  let _ : IsManifold 𝓥 ∞ Y := J.manifold
  obtain ⟨a,ha⟩ := cutMk_surjective 𝓚 x.val
  have hr := (cutMk_mem_regularCut 𝓚 a).mp (ha.symm ▸ x.property)
  let S := graphPlane U L (graphLift hL a.val)
  obtain ⟨p,hp,hpd,hd⟩ := graphPlane_plot hL a hr
  obtain ⟨q,hq,hqd,he⟩ := regular_plot J p x hpd (by rw [hp,ha])
  let D : S →L[ℝ] V := mfderiv 𝓘(ℝ,S) 𝓥 q 0
  let Ω : V [⋀^Fin 2]→L[ℝ] ℝ := J.reducedForm (q 0)
  have hpull := J.reduces hw (fun _ _ hh => hh) (fun b => (cutMk_mem_regularCut 𝓚 b).mp)
    q 0 p hpd he
  have pair (u v : S) : Ω ![D u,D v] = flatForm ι (Fin n) ![u.val.1,v.val.1] := by
    have eq : Ω.compContinuousLinearMap D = liftForm p 0 := hpull
    rw [← comp_form_apply,eq,liftForm_apply,hd,hd]
  have onto := chart_onto hw B hsplit hL a hr hv D Ω pair
  let A : regularLocus L d 1 := ⟨a.val,a.property.1,hr⟩
  let m := regularComponent lam hU f
  have rep (k : σ ⊕ Fin (n+1)) : ∃ u : S,
      u.val.1 = sourceVelocity hL d A (generatorR B k) (generatorTail k) ∧
      hs.intrinsic.field (m k) (q 0) = D u := by
    obtain ⟨u,hu⟩ := velocity_graph hw B hsplit hL a hr (generatorR B k) (generatorTail k)
    refine ⟨u,hu,?_⟩
    symm
    apply hs.intrinsic.field_eq
    intro v
    obtain ⟨w,hw'⟩ := onto v
    have hsm := h.component_smooth B hw hsplit hU J k
    have hme : m k ∘ q =ᶠ[𝓝 0] momentProjection k ∘ splitMoments lam hU f ∘ cutMk 𝓚 ∘ p :=
      he.mono fun _ hz => congrArg (momentProjection k ∘ splitMoments lam hU f) hz.symm
    have hr' : RegularLevel (balance (p 0).val) d := by rwa [hp]
    have ha' : (⟨(p 0).val,(p 0).property.1,hr'⟩ : regularLocus L d 1) = A :=
      Subtype.ext (congrArg (fun z : cutLocus L (affineBalances U lam) d 1 => z.val) hp)
    have ht := (h.moment_pairing B hw hsplit hU p hpd hr' k).2 w
    rw [← hme.fderiv_eq (𝕜 := ℝ),hd,ha'] at ht
    rw [← hw']
    refine (pair w u).trans ?_
    rw [hu]
    exact ht.trans (function_plot_deriv hsm (hqd.mdifferentiableAt (by simp)) w)
  obtain ⟨u,hu,hui⟩ := rep i
  obtain ⟨v,hv',hvj⟩ := rep j
  rw [← hq]
  change Ω ![hs.intrinsic.field (m i) (q 0),hs.intrinsic.field (m j) (q 0)] = 0
  rw [hui,hvj,pair,hu,hv']
  exact source_isotropic hL d A _ _ _ _

end Cutting.Degeneration.Transport

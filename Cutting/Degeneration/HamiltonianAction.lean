module

public import Cutting.Degeneration.RotatingPlot
public import Cutting.Degeneration.RegularHamiltonians
public import Cutting.Degeneration.TangentOrbit

/-!
# The actual period-one rotations generate the Hamiltonian fields

A local representative depends on the quotient chart variable.
Rotate this entire family and differentiate in time as well as in
the chart variable. The resulting contraction equation identifies
the derivative of the projected path with the unique Hamiltonian field.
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

set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1200000

local notation "Y" => regularCut L (affineBalances U lam) d 1 (MonoidHom.ker (phaseMap W))
local notation "𝓥" => 𝓘(ℝ,V)
local notation "𝓚" => (MonoidHom.ker (phaseMap W))

variable (hU : Function.Injective U)

variable [FiniteDimensional ℝ V]

def momentOrbit (B : σ → ι → ℤ)
    (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (e : sourceInterior f ≃ₜ centralOpenOrbit L (affineBalances U lam) d 𝓚)
    (hr : sourceInterior f ⊆ Y) (u : sourceInterior f)
    (k : σ ⊕ Fin (n+1)) (t : ℝ) : Y :=
  Set.inclusion hr (sourceTorus (f := f) B hsplit e (momentPhase k t) u)

def GeneratesMoments (B : σ → ι → ℤ)
    (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0) (hU : Function.Injective U)
    (e : sourceInterior f ≃ₜ centralOpenOrbit L (affineBalances U lam) d 𝓚)
    (hr : sourceInterior f ⊆ Y)
    (J : OrbitAtlas (cutMk 𝓚) Y V) (hs : SymplecticAtlas J) : Prop :=
  letI := J.charts
  letI : IsManifold 𝓥 ∞ Y := J.manifold
  ∀ (u : sourceInterior f) (k : σ ⊕ Fin (n+1)),
    let x : Y := ⟨u.val,hr u.property⟩
    let γ := momentOrbit (f := f) B hsplit e hr u k
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓥 ∞ γ 0 ∧ mfderiv 𝓘(ℝ,ℝ) 𝓥 γ 0 (1 : ℝ) =
      hs.intrinsic.field (regularComponent lam hU f k) x

include h hw in
theorem CutTransport.generates_moments
    (e : sourceInterior f ≃ₜ centralOpenOrbit L (affineBalances U lam) d (phaseMap W).ker)
    (J : OrbitAtlas (cutMk 𝓚) Y V)
    (hs : SymplecticAtlas J) (hD : DenseHamiltonian (f := f) (d := d) (lam := lam) hL hU B hsplit e) :
    GeneratesMoments (f := f) B hsplit hU e h.sourceInterior_regular J hs := by
  let _ := J.charts
  let _ : IsManifold 𝓥 ∞ Y := J.manifold
  intro u k x γ
  let b := chartAt V x
  let z := b x
  obtain ⟨p,hr,hp,he⟩ := J.regular_lift x
  have hpz : cutMk 𝓚 (p z) = u.val := by
    have hi : b.symm z = x := b.left_inv (mem_chart_source V x)
    exact he.self_of_nhds.trans (congrArg Subtype.val hi)
  let r := generatorR B k
  let a := generatorTail k
  let P := fun y : V × ℝ => rotatedRep hL (p y.1) (hr y.1) r a y.2
  have hreg (y : V × ℝ) : RegularLevel (balance (P y).val) d :=
    rotatedRep_regular hL _ _ _ _ _
  let q := fun y : V × ℝ => (⟨cutMk 𝓚 (P y),(cutMk_mem_regularCut _ _).mpr (hreg y)⟩ : Y)
  obtain ⟨hd,ht⟩ := rotating_plot hL p hr hp r a
  have hq : ContMDiffAt 𝓘(ℝ,V × ℝ) 𝓥 ∞ q (z,0) :=
    (J.smooth_iff _ _).mpr ⟨P,hd,Eventually.of_forall fun _ => rfl⟩
  refine field_of_plot hs.intrinsic (h.component_smooth B hw hsplit hU J k)
    (x := x) (c := γ) hq ?_ ?_ ?_
  · filter_upwards [he] with y hy
    apply Subtype.ext
    change cutMk 𝓚 (rotatedRep hL (p y) (hr y) r a 0) = _
    rw [rotatedRep_zero]
    exact hy
  · intro t
    have hu : cutMk 𝓚 (p z) ∈ sourceInterior f := hpz.symm ▸ u.property
    have hv : (⟨_,hu⟩ : sourceInterior f) = u := Subtype.ext hpz
    have hm := hD.rotates (p z) (hr z) hu k t
    rw [hv] at hm
    exact Subtype.ext hm.symm
  intro v
  have heq := J.reduces hw (fun _ _ h' => h') (fun b => (cutMk_mem_regularCut 𝓚 b).mp)
    q (z,0) P hd (Eventually.of_forall fun _ => rfl)
  have hm := (h.moment_pairing B hw hsplit hU P hd (hreg (z,0)) k).2 v
  have hi : P (z,0) = p z := rotatedRep_zero hL _ _ _ _
  have ha : (⟨(P (z,0)).val,(P (z,0)).property.1,hreg (z,0)⟩ : regularLocus L d 1) =
      ⟨(p z).val,(p z).property.1,hr z⟩ :=
    Subtype.ext (congrArg (fun s : cutLocus L (affineBalances U lam) d 1 => s.val) hi)
  rw [ha] at hm
  have hv : fderiv ℝ (fun y => (P y).val) (z,0) (0,1) =
      sourceVelocity hL d ⟨(p z).val,(p z).property.1,hr z⟩ r a := ht
  change plotPull J.reducedForm q (z,0) ![v,(0,1)] = _
  rw [heq,liftForm_apply,hv]
  exact hm

end Cutting.Degeneration.Transport

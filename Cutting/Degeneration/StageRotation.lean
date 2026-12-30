module

public import Cutting.Degeneration.StageAtlas

/-!
# Smooth rotation on the first quotient and on the circle level

A smooth family of phases operates on a smooth local lift by multiplying
the cotangent entries and the cutting coordinate by that phase. The
slice lift criterion converts the result to coordinates in any target
chart, also at representatives fixed by a finite subgroup.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {γ : V → Circle} {x : V}

def IntermediateLiftAt (f : V → rotatedLevel W lam d) (x : V) : Prop :=
  ∃ p : V → originalLevel W lam d, ContDiffAt ℝ ∞ (fun y => (p y).val) x ∧
    ∀ᶠ y in 𝓝 x, firstStage W (p y) = f y

/-- The smooth structure on the intermediate orbifold agrees with
the one obtained by taking the level in the product. -/
theorem intermediateLiftAt_iff (f : V → rotatedLevel W lam d) (x : V) :
    IntermediateLiftAt W f x ↔ HyperLiftAt W (fun y => (f y).val.1) x ∧
      ContDiffAt ℝ ∞ (fun y => (f y).val.2) x := by
  classical
  constructor
  · rintro ⟨p,hp,he⟩
    refine ⟨⟨firstPair W ∘ p,hp.fst,?_⟩,hp.snd.congr_of_eventuallyEq ?_⟩
    · filter_upwards [he] with y hy
      exact congrArg (fun t => t.val.1) hy
    filter_upwards [he] with y hy
    exact congrArg (fun t => t.val.2) hy.symm
  rintro ⟨⟨p,hp,he⟩,hf⟩
  let a (y : V) (h : hyperMk W (p y) = (f y).val.1) : originalLevel W lam d :=
    ⟨((p y).val,(f y).val.2),(originalLevel_iff W lam d _).mpr ⟨(p y).property,by
      rw [← rotationMoment_mk W (p y),h]
      exact (f y).property⟩⟩
  let b (y : V) :=
    if h : hyperMk W (p y) = (f y).val.1 then a y h else a x he.self_of_nhds
  refine ⟨b,(hp.prodMk hf).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [he] with y hy
    simp only [b,dite_eq_left hy]
    rfl
  filter_upwards [he] with y hy
  apply Subtype.ext
  simp only [b,dite_eq_left hy]
  exact Prod.ext hy rfl

theorem rotationMoment_smooth {f : V → HyperOrbit W lam} (hf : HyperLiftAt W f x) :
    ContDiffAt ℝ ∞ (rotationMoment W ∘ f) x := by
  obtain ⟨p,hp,he⟩ := hf
  apply (fibreRotationMoment_smooth.contDiffAt.comp x hp).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact congrArg (rotationMoment W) hy.symm

theorem hyperRotate_smooth {f : V → HyperOrbit W lam} (hf : HyperLiftAt W f x)
    (hγ : ContDiffAt ℝ ∞ (fun y => (γ y : ℂ)) x) :
    HyperLiftAt W (fun y => hyperRotate W (γ y) (f y)) x := by
  obtain ⟨p,hp,he⟩ := hf
  refine ⟨fun y => hyperTurn W (1,γ y) (p y),?_,?_⟩
  · have hw : ContDiffAt ℝ ∞ (fun y i => (γ y : ℂ) * (p y).val.2 i) x :=
      contDiffAt_pi.mpr fun i => hγ.mul (contDiffAt_pi.mp hp.snd i)
    simpa [hyperTurn,stageAct] using hp.fst.prodMk hw
  filter_upwards [he] with y hy
  rw [← hy,hyperRotate_mk]

theorem levelRotate_smooth {f : V → rotatedLevel W lam d} (hf : IntermediateLiftAt W f x)
    (hγ : ContDiffAt ℝ ∞ (fun y => (γ y : ℂ)) x) :
    IntermediateLiftAt W (fun y => levelRotate W (γ y) (f y)) x := by
  obtain ⟨h₁,h₂⟩ := (intermediateLiftAt_iff W f x).mp hf
  exact (intermediateLiftAt_iff W _ _).mpr ⟨hyperRotate_smooth W h₁ hγ,hγ.mul h₂⟩

theorem secondStage_lift (f : V → StagedCut W lam d) (x : V) :
    StagedLiftAt W f x ↔
      ∃ q : V → rotatedLevel W lam d, IntermediateLiftAt W q x ∧
        ∀ᶠ y in 𝓝 x, secondStage W (q y) = f y := by
  simp only [stagedLiftAt_iff,intermediateLiftAt_iff,and_assoc]

end Cutting.Degeneration.Transport

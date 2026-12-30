module

public import Cutting.Degeneration.CutExtension
public import Cutting.Degeneration.WallRotation
public import Cutting.Degeneration.TransportRotation
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Rotation of the positive trajectories and their limits

Pair rotations, the common product phase and the phase of the
auxiliary coordinate all commute with the field. Uniqueness on the
positive fibres identifies the rotated solution. Taking its limit
retains the full symmetry, including at singular residual levels.
-/

@[expose] public noncomputable section

open Set
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d t : ℝ}
variable {F : ℝ → cutLocus L A d 1 → Ambient ι κ}
variable {r : ι → ℂ} {γ e : ℂ} {c : ι → ℂ}

/-- Trajectories with the same starting point agree for every strictly
positive remaining time. -/
def CutUnique (L : Axis κ →L[ℂ] (ι → ℂ)) (A : Set (ι → ℝ)) (d : ℝ) : Prop :=
  ∀ (p q : ℝ → Ambient ι κ), p 1 = q 1 →
    (∀ t ∈ Ioc (0 : ℝ) 1, p t ∈ cutLocus L A d t ∧ HasDerivAt p (-(familyField L (p t))) t) →
    (∀ t ∈ Ioc (0 : ℝ) 1, q t ∈ cutLocus L A d t ∧ HasDerivAt q (-(familyField L (q t))) t) →
    EqOn p q (Ioc 0 1)

theorem rotateAmbient_mem_cutLocus (hr : ∀ i, Complex.normSq (r i) = 1)
    (hγ : Complex.normSq γ = 1) (he : Complex.normSq e = 1)
    {p : Ambient ι κ} (hp : p ∈ cutLocus L A d t) :
    rotateAmbient κ r γ e p ∈ cutLocus L A d t := by
  have h := rotateAmbient_mem_levelAt hr hγ he hp.1
  simp only [cutLocus, mem_ofPred_eq, h.1.2.1]
  exact ⟨h, hp.2⟩

def rotateCut (hr : ∀ i, Complex.normSq (r i) = 1)
    (hγ : Complex.normSq γ = 1) (he : Complex.normSq e = 1)
    (x : cutLocus L A d t) : cutLocus L A d t :=
  ⟨rotateAmbient κ r γ e x.val, rotateAmbient_mem_cutLocus hr hγ he x.property⟩

namespace CutFlow

variable (H : CutFlow L A d F) (hL : Function.Injective L) (hu : CutUnique L A d)
include H hL

theorem cut_mem (x : cutLocus L A d 1) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    F t x ∈ cutLocus L A d t := by
  have h := H.positive.level hL x ht
  rw [H.start] at h
  simp only [cutLocus, mem_ofPred_eq, h.1.2.1]
  exact ⟨h, x.property.2⟩

include hu

/-- The phase of the auxiliary coordinate is allowed to vary
independently of the common product phase. -/
theorem rotate (hr : ∀ i, Complex.normSq (r i) = 1)
    (hγ : Complex.normSq γ = 1) (he : Complex.normSq e = 1)
    (x : cutLocus L A d 1) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    rotateAmbient κ r γ e (F t x) = F t (rotateCut hr hγ he x) := by
  let y := rotateCut hr hγ he x
  refine hu (rotateAmbient κ r γ e ∘ (fun s => F s x)) (fun s => F s y)
    ?_ ?_ (fun s hs => ⟨H.cut_mem hL y hs, H.derivative y s hs⟩) ht
  · rw [Function.comp_apply, H.start, H.start]
    rfl
  · intro s hs
    refine ⟨rotateAmbient_mem_cutLocus hr hγ he (H.cut_mem hL x hs), ?_⟩
    have hs' : (F s x).1 ≠ 0 :=
      (H.parameter x s hs).trans_ne (Complex.ofReal_ne_zero.mpr hs.1.ne')
    rw [Function.comp_apply, positive_rotate_field hL (H.family_mem x s hs) hs' hr hγ he,
      ← map_neg]
    exact (rotateAmbient κ r γ e).hasFDerivAt.comp_hasDerivAt s (H.derivative x s hs)

theorem respects (K : Subgroup (ι → Circle)) : RespectsCut K F := by
  intro x y r _ γ hxy t ht
  have hr (i : ι) := Circle.normSq_coe (r i)
  have hγ := Circle.normSq_coe γ
  have hy : rotateCut hr hγ hγ x = y := Subtype.ext hxy
  rw [← hy]
  exact H.rotate hL hu hr hγ hγ x t ht

/-- All the rotations still commute with the endpoint map. -/
theorem toCentral_rotate (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
    (hr : ∀ i, Complex.normSq (r i) = 1)
    (hγ : Complex.normSq γ = 1) (he : Complex.normSq e = 1)
    (x : cutLocus L A d 1) :
    rotateCut hr hγ he (H.toCentral hL haxis hc x) =
      H.toCentral hL haxis hc (rotateCut hr hγ he x) :=
  Subtype.ext ((H.extension hL haxis hc).equivariant x (rotateCut hr hγ he x)
    (rotateAmbient κ r γ e) (rotateAmbient κ r γ e).continuous (H.rotate hL hu hr hγ he x))

end CutFlow

end Cutting.Degeneration.Transport

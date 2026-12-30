module

public import Cutting.Degeneration.CutCharacter
public import Cutting.Degeneration.ConePointScale
public import Cutting.Degeneration.PhaseSeparation
public import Cutting.Degeneration.ModulusSeparation
public import Cutting.Degeneration.CutScaling
public import Cutting.Degeneration.FrameScaling
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Equality in Proj is equality of compact orbits on the level

Adjust one tag using the projective scaling lemma. After the
adjustment every neutral monomial agrees exactly, even when the
grading has gaps. Recover first the moduli and then the phases.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {A : ι → Fin n → ℂ}
  {c : ι → ℂ} {R : (ι → ℂ) →L[ℂ] Axis (Fin n)} {t : ℝ}
variable {M : Type} [AddCommGroup M] {P : ι → ι → ℤ} {D : M →+ (ι → ℤ)} {lam : ι → ℤ}
  {E : Set (ι → ℝ)} {K : Subgroup (ι → Circle)}

variable {d : ℕ}

abbrev CutProj (A : ι → Fin n → ℂ) (D : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ) (t : ℝ) :=
  ClosedProj (K := ℂ) (R := CutRing A D lam d t) (cutGrade A D lam d t)

def CutWeights.point (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (p : cutLocus L E d t) : CutProj A D lam d t :=
  conePoint (K := ℂ) (R := CutRing A D lam d t) (cutGrade A D lam d t) (H.character D lam d p) (hw.semistable H p)

set_option backward.isDefEq.respectTransparency.types false in
theorem CutWeights.point_eq (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (p q : cutLocus L E d t) :
    hw.point H p = hw.point H q ↔ cutMk K p = cutMk K q := by
  rw [cutMk_eq]
  constructor
  · intro h
    unfold point at h
    obtain ⟨b,hb,he⟩ := conePoint_scale (K := ℂ) (R := CutRing A D lam d t) (𝒜 := cutGrade A D lam d t)
      (f := H.character D lam d p) (g := H.character D lam d q)
      (hf := hw.semistable H p) (hg := hw.semistable H q) h
    have hm := hw.same H (x := cutArray 1 p) (y := cutArray b q) (d := d) (by
      intro m a ha
      rw [H.retag q _ (physical_cutArray b q) m a ha]
      exact he m a ha)
    have hx : (cutArray 1 p).val none ≠ 0 := one_ne_zero
    have hy : (cutArray b q).val none ≠ 0 := hb
    have hn := modulus_separation _ _ _ hx hy (hw.cut_balanced 1 p) (hw.cut_balanced b q) hm
    have hs := hw.scaling_orbit d t _ _ (phase_separation hx (hw.cut_balanced 1 p) hm hn)
    rwa [physical_cutArray,physical_cutArray] at hs
  intro h
  have hr := hw.orbit_scaling d t (cutArray 1 p).val (cutArray 1 q).val one_ne_zero
    (by rw [physical_cutArray,physical_cutArray]; exact h)
  rw [physical_cutArray] at hr
  obtain ⟨b,hb,hs⟩ := hr
  unfold point
  apply conePoint_eq_iff.mpr
  intro m a ha
  have he : H.value D lam d (cutArray b q) a = H.character D lam d p a :=
    Scales.equal H (x := cutArray 1 p) (y := cutArray b q) hs m a ha
  rw [← he,H.retag q _ (physical_cutArray b q) m a ha]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero m hb))

end Cutting.Degeneration.Transport

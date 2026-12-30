module

public import Cutting.Degeneration.MetricSections
public import Cutting.Degeneration.MomentSupport

/-!
# Evaluation on the moment level

The moment equations provide a nonvanishing section of positive
degree. A change of tag rescales each homogeneous evaluation by
the corresponding power, leaving the projective point fixed.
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

def cutArray (b : ℂ) (p : cutLocus L E d t) : pointsAt L t :=
  ⟨tagged b p.val, show physical t (tagged b p.val) ∈ family L by
    rw [physical_tagged t b _ p.property.1.2]
    exact p.property.1.1.1⟩

theorem physical_cutArray (b : ℂ) (p : cutLocus L E d t) :
    physical t (cutArray b p).val = p.val :=
  physical_tagged t b _ p.property.1.2

theorem CutWeights.cut_balanced (hw : CutWeights P D lam E K) (b : ℂ) (p : cutLocus L E d t) :
    Balanced (rows n P lam d) (cutArray b p).val := by
  rw [hw.balanced d t,physical_cutArray]
  exact ⟨p.property.1.1.2.2,p.property.2⟩

def CutFrame.character (H : CutFrame L A c R) (D : M →+ (ι → ℤ)) (lam : ι → ℤ)
    (d : ℕ) (p : cutLocus L E d t) : CutRing A D lam d t →ₐ[ℂ] ℂ :=
  H.value D lam d (cutArray 1 p)

theorem CutFrame.continuous_character (H : CutFrame L A c R) (a : CutRing A D lam d t) :
    Continuous fun p : cutLocus L E d t => H.character D lam d p a := by
  have h : Continuous (fun p : cutLocus L E d t => cutArray 1 p) :=
    ((continuous_tagged 1).comp continuous_subtypeVal).subtype_mk _
  exact (H.continuous_eval a.val).comp h

theorem CutWeights.semistable (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (p : cutLocus L E d t) :
    ConeNonzero (K := ℂ) (R := CutRing A D lam d t) (cutGrade A D lam d t) (H.character D lam d p) := by
  obtain ⟨v,hv,hpos,hn⟩ := balanced_nonvanishing
    (show (cutArray 1 p).val none ≠ 0 from one_ne_zero) (hw.cut_balanced 1 p)
  obtain ⟨a,ha,_,he⟩ := hw.section H t hv
  rw [he] at hn
  exact ⟨v none,hpos,a,ha,right_ne_zero_of_mul hn⟩

theorem CutFrame.retag (H : CutFrame L A c R) (p : cutLocus L E d t)
    (x : pointsAt L t) (hx : physical t x.val = p.val) (m : ℕ)
    (a : CutRing A D lam d t) (ha : a ∈ cutGrade A D lam d t m) :
    H.value D lam d x a = (x.val none)^m * H.character D lam d p a := by
  apply rayGrade_proportional _ D lam d _ (H.eval x) (H.eval (cutArray 1 p)) m _ _ a ha
  intro b e k _ _
  unfold eval
  rw [pairPoint_raw,pairPoint_raw,physical_cutArray,hx]
  rw [show (cutArray 1 p).val none = 1 from rfl,one_pow,mul_one,mul_comm]

theorem CutFrame.tag_ne (H : CutFrame L A c R) (x : pointsAt L t)
    (hx : ConeNonzero (K := ℂ) (R := CutRing A D lam d t) (cutGrade A D lam d t) (H.value D lam d x)) : x.val none ≠ 0 := by
  obtain ⟨m,hm,a,ha,hn⟩ := hx
  intro he
  obtain ⟨v,hv⟩ := (mem_rayGrade _ D lam d _ m a).mp ha
  apply hn
  change H.eval x a.val = 0
  rw [hv]
  unfold eval
  rw [pairPoint_single,he,zero_pow hm.ne',mul_zero]

end Cutting.Degeneration.Transport

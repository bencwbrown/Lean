module

public import Cutting.Degeneration.CutAnalytic
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# The semistable locus and its quotient

Fix the tag to one to work with ordinary points. The GIT relation is
equality of the vanishing tests of all homogeneous semi-invariants.
The quotient topology agrees with the topology of complex Proj.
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

def CutFrame.semistableSet (H : CutFrame L A c R) (D : M →+ (ι → ℤ)) (lam : ι → ℤ)
    (d : ℕ) (t : ℝ) : Set (pointsAt L t) :=
  {x | x.val none = 1 ∧ ConeNonzero (K := ℂ) (R := CutRing A D lam d t) (cutGrade A D lam d t) (H.value D lam d x)}

def CutFrame.gitMap (H : CutFrame L A c R) (D : M →+ (ι → ℤ)) (lam : ι → ℤ)
    (d : ℕ) (t : ℝ) (x : H.semistableSet D lam d t) : AnalyticCut A D lam d t :=
  ⟨conePoint (K := ℂ) (R := CutRing A D lam d t) (cutGrade A D lam d t) (H.value D lam d x.val) x.property.2⟩

theorem CutFrame.gitMap_eq (H : CutFrame L A c R) (x y : H.semistableSet D lam d t) :
    H.gitMap D lam d t x = H.gitMap D lam d t y ↔
      ∀ m, ∀ a ∈ cutGrade A D lam d t m, H.eval x.val a.val = 0 ↔ H.eval y.val a.val = 0 := by
  rw [← (analyticProjEquiv (R := CutRing A D lam d t) (cutGrade A D lam d t)).injective.eq_iff]
  exact conePoint_eq_iff (K := ℂ) (R := CutRing A D lam d t) (𝒜 := cutGrade A D lam d t)
    (f := H.value D lam d x.val) (g := H.value D lam d y.val)
    (hf := x.property.2) (hg := y.property.2)

theorem CutFrame.continuous_gitMap (H : CutFrame L A c R) (D : M →+ (ι → ℤ))
    (lam : ι → ℤ) (d : ℕ) (t : ℝ) : Continuous (H.gitMap D lam d t) :=
  continuous_analyticConePoint (R := CutRing A D lam d t) (cutGrade A D lam d t)
    (fun x : H.semistableSet D lam d t => H.value D lam d x.val) (fun x => x.property.2)
    (fun _ a _ => (H.continuous_eval a.val).comp continuous_subtypeVal)

def CutWeights.inclusion (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (x : cutLocus L E d t) : H.semistableSet D lam d t :=
  ⟨cutArray 1 x,rfl,hw.semistable H x⟩

theorem CutWeights.quotient (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (hc : IsCompact (cutLocus L E d t)) : Topology.IsQuotientMap (H.gitMap D lam d t) := by
  have hi : Continuous (fun x : cutLocus L E d t => hw.inclusion H x) := by
    have h : Continuous (fun x : cutLocus L E d t => cutArray 1 x) :=
      ((continuous_tagged 1).comp continuous_subtypeVal).subtype_mk _
    exact h.subtype_mk _
  apply Topology.IsQuotientMap.of_comp hi (H.continuous_gitMap D lam d t)
  have he : H.gitMap D lam d t ∘ (fun x : cutLocus L E d t => hw.inclusion H x) =
      (hw.homeo H hc) ∘ cutMk K := by
    funext x
    apply (analyticProjEquiv (R := CutRing A D lam d t) (cutGrade A D lam d t)).injective
    exact (hw.homeo_mk H hc x).symm
  rw [he]
  exact (hw.homeo H hc).isQuotientMap.comp (cutMk_isQuotientMap K)

/-- The topological quotient by homogeneous vanishing tests. -/
abbrev CutFrame.GIT (H : CutFrame L A c R) (D : M →+ (ι → ℤ)) (lam : ι → ℤ)
    (d : ℕ) (t : ℝ) := Quotient (Setoid.ker (H.gitMap D lam d t))

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.BalancedLift
public import Cutting.Degeneration.CutPoint
public import Cutting.Degeneration.ConePointOnto
public import Cutting.Degeneration.CutDescent
public import Cutting.Degeneration.FiniteRay

/-!
# The compact quotient is the complex Proj of the semi-invariant ring

The same evaluation defines the map in every fibre. Compactness
enters only for continuity of the inverse.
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

set_option backward.isDefEq.respectTransparency.types false

abbrev AnalyticCut (A : ι → Fin n → ℂ) (D : M →+ (ι → ℤ)) (lam : ι → ℤ)
    (d : ℕ) (t : ℝ) :=
  AnalyticProj (R := CutRing A D lam d t) (cutGrade A D lam d t)

theorem CutWeights.point_onto (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (p : CutProj A D lam d t) :
    ∃ q : cutLocus L E d t, hw.point H q = p := by
  let : Algebra.FiniteType ℂ (CutRing A D lam d t) :=
    ray_finiteType (axis A (t : ℂ)) D lam d (axis_linear _ _)
  obtain ⟨f,hf,rfl⟩ := conePoint_onto (K := ℂ) (R := CutRing A D lam d t)
    (cutGrade A D lam d t) p
  obtain ⟨x,hx,he⟩ := hw.balanced_lift H f hf
  obtain ⟨hd,hE⟩ := (hw.balanced d t x.val).mp hx
  let q : cutLocus L E d t := ⟨physical t x.val,⟨⟨x.property,rfl,hd⟩,rfl⟩,hE⟩
  have htag : x.val none ≠ 0 := by
    obtain ⟨m,hm,a,ha,hn⟩ := hf
    exact H.tag_ne x (d := d) (D := D) (lam := lam) ⟨m,hm,a,ha,by rwa [he _ _ ha]⟩
  refine ⟨q,?_⟩
  unfold point
  apply conePoint_eq_iff.mpr
  intro m a ha
  rw [← he m a ha,H.retag q x rfl m a ha,mul_eq_zero,or_iff_right (pow_ne_zero _ htag)]

def CutWeights.homeo (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (hc : IsCompact (cutLocus L E d t)) :
    CutOrbit L E d t K ≃ₜ AnalyticCut A D lam d t := by
  letI : Algebra.FiniteType ℂ (CutRing A D lam d t) :=
    ray_finiteType (axis A (t : ℂ)) D lam d (axis_linear _ _)
  exact cutProjHomeo (R := CutRing A D lam d t) K hc (cutGrade A D lam d t)
    (H.character D lam d) (hw.semistable H)
    (fun _ a _ => H.continuous_character a) (hw.point_onto H) (hw.point_eq H)

theorem CutWeights.homeo_mk (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (hc : IsCompact (cutLocus L E d t)) (x : cutLocus L E d t) :
    (hw.homeo H hc (cutMk K x)).point = hw.point H x := by
  rfl


end Cutting.Degeneration.Transport

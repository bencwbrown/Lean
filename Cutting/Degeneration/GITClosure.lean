module

public import Cutting.Degeneration.ComplexOrbit

/-!
# The orbit-closure criterion for GIT

A semistable orbit need not meet the compact moment level. Its
affine closure meets that level in precisely one compact orbit.
Two semistable points have the same image in Proj precisely when
their closures have a common semistable point.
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

theorem CutWeights.closure_meets (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (x : H.semistableSet D lam d t) :
    ∃ p : cutLocus L E d t, p.val ∈ closure (complexOrbit D (H.representative x)) := by
  obtain ⟨z,hb,hz,_⟩ := hw.balanced_lift_in H (H.value D lam d x.val) x.property.2
    x.val (fun _ => rfl) (closure (complexOrbit D (H.representative x)))
    (subset_closure (complexOrbit_self _ _)) isClosed_closure (complexOrbit_stable _ _)
  obtain ⟨hd,hE⟩ := (hw.balanced d t z.val).mp hb
  exact ⟨⟨physical t z.val,⟨⟨z.property,rfl,hd⟩,rfl⟩,hE⟩,hz⟩

theorem CutWeights.closure_iff (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (x : H.semistableSet D lam d t) (p : cutLocus L E d t) :
    p.val ∈ closure (complexOrbit D (H.representative x)) ↔
      hw.point H p = (H.gitMap D lam d t x).point := by
  have hinc (y : cutLocus L E d t)
      (hy : y.val ∈ closure (complexOrbit D (H.representative x))) :
      hw.point H y = (H.gitMap D lam d t x).point := by
    have he : H.representative (hw.inclusion H y) = y.val := physical_cutArray 1 y
    rw [← he] at hy
    exact congrArg AnalyticProj.point (H.git_of_closure x (hw.inclusion H y) hy)
  refine ⟨hinc p,fun hp => ?_⟩
  obtain ⟨q,hq⟩ := hw.closure_meets H x
  have he := (hw.point_eq H q p).mp ((hinc q hq).trans hp.symm)
  have hs := hw.orbit_scaling d t (cutArray 1 q).val (cutArray 1 p).val one_ne_zero
    (by rw [physical_cutArray,physical_cutArray]; exact (cutMk_eq K q p).mp he)
  rw [physical_cutArray] at hs
  obtain ⟨b,_,r,γ,hr,hγ,hD,hrot,_⟩ := hs
  rw [physical_tagged t b _ p.property.1.2,physical_cutArray] at hrot
  rw [hrot]
  exact complexOrbit_stable D _ _ hq r γ hr hγ hD

theorem CutWeights.unique_orbit (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (x : H.semistableSet D lam d t) :
    ∃ p : cutLocus L E d t, ∀ q : cutLocus L E d t,
      q.val ∈ closure (complexOrbit D (H.representative x)) ↔ cutMk K q = cutMk K p := by
  obtain ⟨p,hp⟩ := hw.closure_meets H x
  refine ⟨p,fun q => ?_⟩
  rw [hw.closure_iff H x q,← hw.point_eq H q p,(hw.closure_iff H x p).mp hp]

theorem CutWeights.git_iff_closures (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (x y : H.semistableSet D lam d t) :
    H.gitMap D lam d t x = H.gitMap D lam d t y ↔
      ∃ z : H.semistableSet D lam d t,
        H.representative z ∈ closure (complexOrbit D (H.representative x)) ∧
        H.representative z ∈ closure (complexOrbit D (H.representative y)) := by
  constructor
  · intro he
    obtain ⟨p,hp⟩ := hw.closure_meets H x
    refine ⟨hw.inclusion H p,?_⟩
    rw [show H.representative (hw.inclusion H p) = p.val from physical_cutArray 1 p]
    exact ⟨hp,(hw.closure_iff H y p).mpr
      (((hw.closure_iff H x p).mp hp).trans (congrArg AnalyticProj.point he))⟩
  rintro ⟨z,hx,hy⟩
  exact (H.git_of_closure x z hx).symm.trans (H.git_of_closure y z hy)

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.CutGIT

/-!
# Complex orbits and their closures

The orbit lives in the original affine coordinates. We take its
closure there, and test the result at semistable points only.
The tag is used for the proof, never as an extra orbit parameter.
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

/-- The residual kernel in the complex pair torus, together with the
complex cutting factor. -/
def complexOrbit (D : M →+ (ι → ℤ)) (p : Ambient ι (Fin n)) : Set (Ambient ι (Fin n)) :=
  {q | ∃ (r : ι → ℂ) (γ : ℂ), (∀ i, r i ≠ 0) ∧ γ ≠ 0 ∧
    (∀ v, ∏ i, r i ^ (D v i) = 1) ∧ rotateAmbient (Fin n) r γ γ p = q}

theorem complexOrbit_self (D : M →+ (ι → ℤ)) (p : Ambient ι (Fin n)) :
    p ∈ complexOrbit D p :=
  ⟨fun _ => 1,1,fun _ => one_ne_zero,one_ne_zero,by simp,by
    ext <;> simp [rotateAmbient,diagonalPhase]⟩

theorem complexOrbit_stable (D : M →+ (ι → ℤ)) (p : Ambient ι (Fin n))
    (q : Ambient ι (Fin n)) (hq : q ∈ closure (complexOrbit D p))
    (r : ι → ℂ) (γ : ℂ) (hr : ∀ i, r i ≠ 0) (hγ : γ ≠ 0)
    (hD : ∀ v, ∏ i, r i ^ (D v i) = 1) :
    rotateAmbient (Fin n) r γ γ q ∈ closure (complexOrbit D p) := by
  have hmap : MapsTo (rotateAmbient (Fin n) r γ γ) (complexOrbit D p) (complexOrbit D p) := by
    rintro _ ⟨u,b,hu,hb,hD',rfl⟩
    refine ⟨fun i => r i * u i,γ*b,fun i => mul_ne_zero (hr i) (hu i),mul_ne_zero hγ hb,?_,?_⟩
    · intro v
      simp only [mul_zpow,Finset.prod_mul_distrib,hD,hD',one_mul]
    refine Prod.ext rfl (Prod.ext (funext fun i => mul_assoc _ _ _) (Prod.ext ?_
      (Prod.ext (funext fun j => mul_assoc _ _ _) (mul_assoc _ _ _))))
    funext i
    change γ * b / (r i * u i) * p.2.2.1 i = γ / r i * (b / u i * p.2.2.1 i)
    rw [← div_mul_div_comm,mul_assoc]
  exact hmap.closure (rotateAmbient (Fin n) r γ γ).continuous hq

variable {H : CutFrame L A c R}

def CutFrame.representative (H : CutFrame L A c R) (x : H.semistableSet D lam d t) :
    Ambient ι (Fin n) := physical t x.val.val

theorem CutFrame.tagged_representative (H : CutFrame L A c R) (x : H.semistableSet D lam d t) :
    tagged 1 (H.representative x) = x.val.val := by
  funext i
  rcases i with (_|((i|i)|(_|j)))
  · exact x.property.1.symm
  all_goals rfl

private theorem change_tag (H : CutFrame L A c R)
    (x y : pointsAt L t) (he : physical t x.val = physical t y.val)
    (hy : y.val none = 1) (m : ℕ) (a : CutRing A D lam d t)
    (ha : a ∈ cutGrade A D lam d t m) :
    H.value D lam d x a = x.val none ^ m * H.value D lam d y a := by
  apply rayGrade_proportional _ D lam d _ (H.eval x) (H.eval y) m _ _ a ha
  intro b e k _ _
  unfold CutFrame.eval
  rw [pairPoint_raw,pairPoint_raw,he,hy,one_pow,mul_one,mul_comm]

theorem CutFrame.orbit_lift (H : CutFrame L A c R) (x : H.semistableSet D lam d t)
    {p : Ambient ι (Fin n)} (hp : p ∈ complexOrbit D (H.representative x)) :
    ∃ y : H.semistableSet D lam d t, y.val.val = tagged 1 p ∧
      H.gitMap D lam d t y = H.gitMap D lam d t x := by
  obtain ⟨r,γ,hr,hγ,hD,rfl⟩ := hp
  let q := rotateAmbient (Fin n) r γ γ (H.representative x)
  let b := (∏ i, r i ^ lam i)⁻¹ * (γ ^ d)⁻¹ * x.val.val none
  have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero
    (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hr i)))
    (inv_ne_zero (pow_ne_zero _ hγ))) (by rw [x.property.1]; exact one_ne_zero)
  have hq (a : ℂ) : physical t (tagged a q) = q := physical_tagged t a q rfl
  have hs : Scales D lam d t x.val.val (tagged b q) := ⟨r,γ,hr,hγ,hD,hq b,rfl⟩
  let z : pointsAt L t := ⟨_,hs.mem x.val.property⟩
  have hz : physical t z.val ∈ family L := z.property
  have hy : physical t (tagged 1 q) ∈ family L := by rw [hq,← hq b]; exact hz
  let y : pointsAt L t := ⟨tagged 1 q,hy⟩
  have he (m) (a) (ha : a ∈ cutGrade A D lam d t m) :
      H.value D lam d y a = 0 ↔ H.value D lam d x.val a = 0 := by
    have h : H.value D lam d z a = H.value D lam d x.val a :=
      Scales.equal H (x := x.val) (y := z) hs m a ha
    rw [← h,change_tag H z y ((hq b).trans (hq 1).symm) rfl m a ha,mul_eq_zero,
      or_iff_right (pow_ne_zero m (show z.val none ≠ 0 from hb))]
  obtain ⟨m,hm,a,ha,hn⟩ := x.property.2
  exact ⟨⟨y,rfl,m,hm,a,ha,(he m a ha).not.mpr hn⟩,rfl,
    (H.gitMap_eq _ _).mpr he⟩

theorem CutFrame.git_of_closure (H : CutFrame L A c R) (x y : H.semistableSet D lam d t)
    (hy : H.representative y ∈ closure (complexOrbit D (H.representative x))) :
    H.gitMap D lam d t y = H.gitMap D lam d t x := by
  let : Algebra.FiniteType ℂ (CutRing A D lam d t) :=
    ray_finiteType (axis A (t : ℂ)) D lam d (axis_linear _ _)
  let S := {z : H.semistableSet D lam d t | H.gitMap D lam d t z = H.gitMap D lam d t x}
  have hc : IsClosed S := isClosed_eq (H.continuous_gitMap D lam d t) continuous_const
  suffices y ∈ closure S by rw [hc.closure_eq] at this; exact this
  rw [closure_subtype,closure_subtype,← H.tagged_representative y]
  have hmap : MapsTo (tagged 1) (complexOrbit D (H.representative x))
      (Subtype.val '' (Subtype.val '' S)) := by
    intro p hp
    obtain ⟨w,hw,he⟩ := H.orbit_lift x hp
    exact ⟨w.val,⟨w,he,rfl⟩,hw⟩
  exact hmap.closure (continuous_tagged 1) hy

end Cutting.Degeneration.Transport

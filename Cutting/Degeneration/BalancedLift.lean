module

public import Cutting.Degeneration.MetricSections
public import Cutting.Degeneration.CutScaling
public import Cutting.Degeneration.FrameScaling
public import Cutting.Degeneration.FrameOnto
public import Cutting.Degeneration.RawSupport
public import Cutting.Degeneration.RayCharacterLift
public import Cutting.Degeneration.BalancedMinimum
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A balanced representative of each nonzero cone character

First lift through the Reynolds projection and recover the coordinates.
Hold the values of all homogeneous sections fixed. This closed set is
preserved by the positive real actions, and a single nonzero section
provides the monomial needed for compactness of cost sublevels.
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

theorem CutFrame.lift (H : CutFrame L A c R) (f : CutRing A D lam d t →ₐ[ℂ] ℂ) :
    ∃ x : pointsAt L t, ∀ a, H.value D lam d x a = f a := by
  obtain ⟨φ,hφ⟩ := ray_character_lift (axis A (t : ℂ)) D lam d (axis_linear _ _) f
  obtain ⟨x,rfl⟩ := H.onto t φ
  exact ⟨x,hφ⟩

theorem CutWeights.balanced_lift_in (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (f : CutRing A D lam d t →ₐ[ℂ] ℂ) (hf : ConeNonzero (K := ℂ) (R := CutRing A D lam d t) (cutGrade A D lam d t) f)
    (x : pointsAt L t) (hx : ∀ a, H.value D lam d x a = f a)
    (V : Set (Ambient ι (Fin n))) (hv : physical t x.val ∈ V) (hc : IsClosed V)
    (hi : ∀ p ∈ V, ∀ (r : ι → ℂ) (γ : ℂ), (∀ i, r i ≠ 0) → γ ≠ 0 →
      (∀ v, ∏ i, r i ^ (D v i) = 1) → rotateAmbient (Fin n) r γ γ p ∈ V) :
    ∃ x : pointsAt L t, Balanced (rows n P lam d) x.val ∧ physical t x.val ∈ V ∧
      ∀ m, ∀ a ∈ cutGrade A D lam d t m, H.value D lam d x a = f a := by
  let S : Set (pointsAt L t) :=
    {y | ∀ m, ∀ a ∈ cutGrade A D lam d t m, H.value D lam d y a = f a}
  have hs : IsClosed S := by
    unfold S
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (H.continuous_eval a.val) continuous_const
  let T : Set (ArrayPoint ι n) := (Subtype.val '' S) ∩ physical t ⁻¹' V
  have ht : IsClosed T := ((H.closed t).isClosedMap_subtypeVal S hs).inter
    (hc.preimage (continuous_physical t))
  have hne : T.Nonempty := ⟨_, ⟨x, fun _ a _ => hx a,rfl⟩,hv⟩
  have hact : ∀ y ∈ T, ∀ j : Option ι, ∀ b : ℝ,
      (fun i => (Real.exp (b * (rows n P lam d j i : ℝ)) : ℂ) * y i) ∈ T := by
    rintro _ ⟨⟨y,hy,rfl⟩,hyV⟩ j b
    have he := hw.row_scaling d t y.val j b
    let z : pointsAt L t := ⟨_,he.mem y.property⟩
    have hz : physical t z.val ∈ V := by
      obtain ⟨r,γ,hr,hγ,hD,hrot,_⟩ := he
      exact Set.mem_of_eq_of_mem hrot (hi _ hyV r γ hr hγ hD)
    refine ⟨⟨z,?_,rfl⟩,hz⟩
    intro m a ha
    exact (Scales.equal H (x := y) (y := z) he m a ha).trans (hy m a ha)
  obtain ⟨m,hm,a,ha,hn⟩ := hf
  rw [← hx a] at hn
  obtain ⟨b,e,k,hβ,hD,hne'⟩ := exists_raw _ D lam d _ (H.eval x) m a ha hn
  obtain ⟨v,hv,hpos,hv'⟩ := hw.neutral_of_raw H d x m hm b e k hβ hD hne'
  have hvT : ∀ z ∈ T, (∏ i, z i ^ v i) = ∏ i, x.val i ^ v i := by
    rintro _ ⟨⟨y,hy,rfl⟩,_⟩
    exact hw.same H (x := y) (y := x) (fun l u hu => (hy l u hu).trans (hx u).symm) v hv
  obtain ⟨_,⟨⟨y,hy,rfl⟩,hyV⟩,hb⟩ := balanced_minimum _ T hne ht hact ⟨v,hpos,_,hv',hvT⟩
  exact ⟨y,hb,hyV,hy⟩

theorem CutWeights.balanced_lift (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    (f : CutRing A D lam d t →ₐ[ℂ] ℂ) (hf : ConeNonzero (K := ℂ) (R := CutRing A D lam d t) (cutGrade A D lam d t) f) :
    ∃ x : pointsAt L t, Balanced (rows n P lam d) x.val ∧
      ∀ m, ∀ a ∈ cutGrade A D lam d t m, H.value D lam d x a = f a := by
  obtain ⟨x,hx⟩ := H.lift f
  obtain ⟨y,hb,_,hy⟩ := hw.balanced_lift_in H f hf x hx univ (mem_univ _) isClosed_univ
    (fun _ _ _ _ _ _ _ => mem_univ _)
  exact ⟨y,hb,hy⟩

end Cutting.Degeneration.Transport

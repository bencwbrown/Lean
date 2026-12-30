module

public import Cutting.Degeneration.ActiveRatio
public import Cutting.Degeneration.ModulusSeparation
public import Cutting.Degeneration.PhaseSeparation

/-!
# From a smooth Laurent slice to a balanced lift

The active splitting detects every ordinary weight. It supplies
the rank hypothesis for the local moment equation after dependent
rows are removed. The tag is auxiliary and is held constant when
applying the implicit function theorem.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration

variable {I J : Type} [Fintype I] [Fintype J]
variable {W : J → Option I → ℤ}

variable {p : Option I → ℂ} {B : J → I → ℤ}

theorem ActiveDual.detects (h : ActiveDual W p B)
    (u : J → ℝ) (hu : ∀ i : I, p (some i) ≠ 0 →
      ∑ j, u j * (W j (some i) : ℝ) = 0) (i : I) :
    ∑ j, u j * (W j (some i) : ℝ) = 0 := by
  have hsum (k : J) :
      (W k (some i) : ℝ) = -∑ l : I, (W k (some l) : ℝ) * (offset W B (some i) (some l) : ℝ) := by
    have e := h.weight k i
    rw [Fintype.sum_option,offset_tag,mul_zero,zero_add] at e
    have e' := congrArg (fun z : ℤ => (z : ℝ)) e
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_neg] at e'
    rw [e',neg_neg]
  simp_rw [hsum,mul_neg,Finset.mul_sum]
  rw [Finset.sum_neg_distrib,Finset.sum_comm]
  suffices hh : ∀ l : I, ∑ k, u k * ((W k (some l) : ℝ) * (offset W B (some i) (some l) : ℝ)) = 0 by
    simp only [hh,Finset.sum_const_zero,neg_zero]
  intro l
  simp only [← mul_assoc,← Finset.sum_mul]
  by_cases hl : p (some l) = 0
  · rw [h.support _ _ hl,Int.cast_zero,mul_zero]
  rw [hu l hl,zero_mul]

def setTag (a : ℂ) (p : Option I → ℂ) : Option I → ℂ
  | none => a
  | some i => p (some i)

omit [Fintype J] in
theorem setTag_balanced {q : Option I → ℂ} (a : ℂ) (h : Balanced W q) :
    Balanced W (setTag a q) := by
  intro j
  rw [← h j]
  exact Finset.sum_congr rfl fun i _ => by cases i <;> rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}

theorem SmoothRatios.local_orbits {f : V → Option I → ℂ} (hs : SmoothRatios W f x)
    (ha : ActiveDual W (f x) B) (hb : ∀ y, Balanced W (f y)) (hx : ∀ y, f y none = 1)
    (hg : ∃ g : (Option I → ℂ) → (Option I → ℂ), g (f x) = f x ∧ ContDiffAt ℝ ∞ g (f x) ∧
      ∀ᶠ y in 𝓝 (f x), Balanced W (g y) ∧ SameMonomials W y (g y) ∧
        (y none ≠ 0 → g y none ≠ 0)) :
    ∃ z : V → Option I → ℂ, z x = f x ∧ ContDiffAt ℝ ∞ z x ∧
      ∀ᶠ y in 𝓝 x, ∃ u : J → Circle, ∀ i : I, z y (some i) =
        ((∏ j, u j ^ W j (some i) : Circle) : ℂ) * f y (some i) := by
  obtain ⟨g,hg,hd,he⟩ := hg
  let a := fun y => adjust W B (f x) (f y)
  let b := fun y => setTag 1 (a y)
  have hn (y) : f y none ≠ 0 := by rw [hx]; exact one_ne_zero
  have hbx : b x = f x := by
    simp only [b,a,adjust_self]
    funext i
    cases i with
    | none => exact (hx x).symm
    | some => rfl
  have hb' : ContDiffAt ℝ ∞ b x := by
    apply contDiffAt_pi.mpr
    rintro (_|i)
    · exact contDiffAt_const
    exact hs.adjusted ha (hb x) (hn x) i
  refine ⟨g ∘ b,show g (b x) = f x by rw [hbx,hg],
    (show ContDiffAt ℝ ∞ g (b x) by rw [hbx]; exact hd).comp x hb',?_⟩
  rw [← hbx] at he
  filter_upwards [hb'.continuousAt.eventually he] with y hy
  obtain ⟨hyb,hym,hyn⟩ := hy
  let z := setTag (a y none * g (b y) none) (g (b y))
  have hnz : z none ≠ 0 := mul_ne_zero (adjust_tag W B _ _ (hn y)) (hyn one_ne_zero)
  have hm : SameMonomials W (f y) z := by
    intro v hv
    rw [adjust_same W B (f x) (f y) v hv]
    have h := hym v hv
    simp only [Fintype.prod_option,b,setTag,one_pow,one_mul] at h
    change monoValue v (a y) = monoValue v z
    simp only [monoValue,Fintype.prod_option,z,setTag,mul_pow,mul_assoc]
    exact congrArg (fun w => a y none ^ v none * w) h
  have hbal : Balanced W z := setTag_balanced _ hyb
  have hh := modulus_separation W (f y) z (hn y) hnz (hb y) hbal hm
  obtain ⟨u,hu⟩ := phase_separation (hn y) (hb y) hm hh
  exact ⟨u,fun i => hu (some i)⟩

end Cutting.Degeneration

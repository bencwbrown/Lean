module

public import Cutting.Degeneration.FiniteSlice

/-!
# Changes of orbifold coordinates

An arrow g between two representatives extends to a smooth germ
by applying g and normalising in the target slice. Two continuous
families of arrows agreeing at the base point and landing in the
same slice agree as germs. Indeed their ratio is continuous with
values in a finite stabiliser. This proves the composition law
even at nonfree orbits.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E A G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CommGroup G] [TopologicalSpace G]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {R : SliceAction E A G} {Z : Set E} {p q : Z} {m : ℕ}

namespace FiniteSlice

variable (C : FiniteSlice R Z p m) (D : FiniteSlice R Z q m)
  {r : Z} (J : FiniteSlice R Z r m) (g h : G)
  {z w v : Fin m → ℝ}

def changeCoord (z : Fin m → ℝ) :=
  D.coords.read (D.normalise (R.act g (C.coords.lift z)))

def arrow (z : Fin m → ℝ) :=
  R.exp (D.angle (R.act g (C.coords.lift z))) * g

theorem changeCoord_at (hw : w ∈ D.coords.D)
    (hg : R.act g (C.coords.lift z) = D.coords.lift w) :
    C.changeCoord D g z = w := by
  rw [changeCoord,hg,D.fixes (D.coords.back hw),D.coords.right hw]

theorem arrow_at (hw : w ∈ D.coords.D)
    (hg : R.act g (C.coords.lift z) = D.coords.lift w) :
    C.arrow D g z = g := by
  rw [arrow,hg,D.zero _ (D.coords.back hw),R.exp_zero,one_mul]

theorem changeCoord_smooth (hz : z ∈ C.coords.D) (hw : w ∈ D.coords.D)
    (hg : R.act g (C.coords.lift z) = D.coords.lift w) :
    ContDiffAt ℝ ∞ (C.changeCoord D g) z := by
  have hy : R.act g (C.coords.lift z) ∈ D.P := hg.symm ▸ D.coords.back hw
  have hy' : D.normalise (R.act g (C.coords.lift z)) ∈ D.P := by rwa [D.fixes hy]
  have h₁ := (R.act g).contDiff.contDiffAt.comp z (C.coords.lift_smooth z hz)
  have h₂ := (D.normalise_smooth hy).comp z h₁
  exact (D.coords.smooth _ hy').comp z h₂

theorem changeCoord_lifts (hinv : ∀ k, MapsTo (R.act k) Z Z)
    (hz : z ∈ C.coords.D) (hw : w ∈ D.coords.D)
    (hg : R.act g (C.coords.lift z) = D.coords.lift w) :
    ∀ᶠ t in 𝓝 z, C.changeCoord D g t ∈ D.coords.D ∧
      R.act (C.arrow D g t) (C.coords.lift t) = D.coords.lift (C.changeCoord D g t) := by
  have hy : R.act g (C.coords.lift z) ∈ D.P := hg.symm ▸ D.coords.back hw
  have hc := (R.act g).continuous.continuousAt.comp
    (C.coords.lift_smooth z hz).continuousAt
  filter_upwards [C.coords.openD.eventually_mem hz,
    hc.eventually (D.correct _ hy)] with t ht h
  have hm : D.normalise (R.act g (C.coords.lift t)) ∈ D.P :=
    h (hinv g (C.level (C.coords.back ht)))
  refine ⟨D.coords.forward hm,?_⟩
  rw [arrow,R.mul,changeCoord,D.coords.left hm]
  rfl

variable [IsTopologicalGroup G]

theorem arrow_continuous (hz : z ∈ C.coords.D) (hw : w ∈ D.coords.D)
    (hg : R.act g (C.coords.lift z) = D.coords.lift w) :
    ContinuousAt (C.arrow D g) z := by
  have hy : R.act g (C.coords.lift z) ∈ D.P := hg.symm ▸ D.coords.back hw
  have h₁ := (R.act g).continuous.continuousAt.comp (C.coords.lift_smooth z hz).continuousAt
  have h₂ := (D.smooth _ hy).continuousAt.comp (f := R.act g ∘ C.coords.lift) h₁
  have h₃ := R.exp_cont.continuousAt.comp h₂
  exact h₃.mul (continuousAt_const (y := g))

variable [T2Space G]

theorem arrow_unique {a b : (Fin m → ℝ) → G} (ha : ContinuousAt a z)
    (hb : ContinuousAt b z) (he : a z = b z) {x : (Fin m → ℝ) → E}
    (hs : ∀ᶠ t in 𝓝 z, R.act (a t) (x t) ∈ D.P ∧ R.act (b t) (x t) ∈ D.P) :
    a =ᶠ[𝓝 z] b := by
  have hf : Set.Finite (R.stabiliser q.val : Set G) := Set.finite_coe_iff.mp D.finite
  have ho := (show Set.Finite ((R.stabiliser q.val : Set G) \ {1}) from hf.sdiff).isClosed.isOpen_compl
  have hm : a z * (b z)⁻¹ ∈ ((R.stabiliser q.val : Set G) \ {1})ᶜ := by
    rw [he,mul_inv_cancel]
    exact fun h => h.2 rfl
  filter_upwards [(ha.mul hb.inv).eventually (ho.eventually_mem hm),hs] with t ht ht'
  have hr : a t * (b t)⁻¹ ∈ R.stabiliser q.val := by
    apply D.returns _ ht'.2
    rw [← R.mul,inv_mul_cancel_right]
    exact ht'.1
  exact mul_inv_eq_one.mp (by
    by_contra h
    exact ht ⟨hr,h⟩)


/-- Composition agrees as a germ for each specified pair of arrows. -/
theorem changeCoord_comp (hinv : ∀ k, MapsTo (R.act k) Z Z)
    (hz : z ∈ C.coords.D) (hw : w ∈ D.coords.D) (hv : v ∈ J.coords.D)
    (hg : R.act g (C.coords.lift z) = D.coords.lift w)
    (hh : R.act h (D.coords.lift w) = J.coords.lift v) :
    (fun t => D.arrow J h (C.changeCoord D g t) * C.arrow D g t) =ᶠ[𝓝 z]
      C.arrow J (h*g) ∧
    D.changeCoord J h ∘ C.changeCoord D g =ᶠ[𝓝 z] C.changeCoord J (h*g) := by
  have hgh : R.act (h*g) (C.coords.lift z) = J.coords.lift v := by rw [R.mul,hg,hh]
  have hc : Tendsto (C.changeCoord D g) (𝓝 z) (𝓝 w) := by
    rw [← C.changeCoord_at D g hw hg]
    exact (C.changeCoord_smooth D g hz hw hg).continuousAt
  have h₁ := C.changeCoord_lifts D g hinv hz hw hg
  have h₂ := hc.eventually (D.changeCoord_lifts J h hinv hw hv hh)
  have h₃ := C.changeCoord_lifts J (h*g) hinv hz hv hgh
  have he : (fun t => D.arrow J h (C.changeCoord D g t) * C.arrow D g t) =ᶠ[𝓝 z]
      C.arrow J (h*g) := by
    refine J.arrow_unique ?_ (C.arrow_continuous J (h*g) hz hv hgh) ?_ (x := C.coords.lift) ?_
    · have ht : ContinuousAt (D.arrow J h ∘ C.changeCoord D g) z := by
        unfold ContinuousAt
        rw [Function.comp_apply,C.changeCoord_at D g hw hg]
        exact (D.arrow_continuous J h hw hv hh).tendsto.comp hc
      exact ht.mul (C.arrow_continuous D g hz hw hg)
    · rw [C.changeCoord_at D g hw hg,D.arrow_at J h hv hh,C.arrow_at D g hw hg,
        C.arrow_at J (h*g) hv hgh]
    filter_upwards [h₁,h₂,h₃] with t ht ht' ht''
    rw [R.mul,ht.2,ht'.2,ht''.2]
    exact ⟨J.coords.back ht'.1,J.coords.back ht''.1⟩
  refine ⟨he,?_⟩
  filter_upwards [h₁,h₂,h₃,he] with t ht ht' ht'' he'
  have heq := congrArg (fun k => J.coords.read (R.act k (C.coords.lift t))) he'
  rw [R.mul,ht.2,ht'.2,ht''.2,J.coords.right ht'.1,J.coords.right ht''.1] at heq
  exact heq

omit [IsTopologicalGroup G] [T2Space G] in
theorem changeCoord_one (hz : z ∈ C.coords.D) :
    C.changeCoord C 1 =ᶠ[𝓝 z] id := by
  filter_upwards [C.coords.openD.eventually_mem hz] with t ht
  exact C.changeCoord_at C 1 ht (R.one _)

theorem changeCoord_inv (hinv : ∀ k, MapsTo (R.act k) Z Z)
    (hz : z ∈ C.coords.D) (hw : w ∈ D.coords.D)
    (hg : R.act g (C.coords.lift z) = D.coords.lift w) :
    D.changeCoord C g⁻¹ ∘ C.changeCoord D g =ᶠ[𝓝 z] id := by
  have hi : R.act g⁻¹ (D.coords.lift w) = C.coords.lift z := by
    rw [← hg,← R.mul,inv_mul_cancel,R.one]
  have hc := (C.changeCoord_comp D C g g⁻¹ hinv hz hw hz hg hi).2
  rw [inv_mul_cancel] at hc
  exact hc.trans (C.changeCoord_one hz)

end FiniteSlice

end Cutting.Degeneration.Transport

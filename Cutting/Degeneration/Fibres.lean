module

public import Cutting.Degeneration.PairRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The parameter and the punctured family

We take slot zero for q. The remaining slots are y and the transverse variables.
After replacing each wᵢ by wᵢ/cᵢ, the right hand sides have coefficient one on q.
Over any base with a unit u the substitution s ↦ u s identifies the equations
at t with those at u t. In particular it works over the punctured base itself.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open MvPolynomial
open Cutting.Hypertoric

variable {ι R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {F : ι → R} {G : ι → S} {H : ι → T}

/-- Apply a change of coefficients, fixing z and w. -/
def pairMap (f : R →+* S) (hf : ∀ i, f (F i) = G i) :
    PairRing F →+* PairRing G :=
  Ideal.Quotient.lift (relations F) ((Ideal.Quotient.mk (relations G)).comp (map f)) (by
    intro x hx
    have h : relations F ≤ RingHom.ker ((Ideal.Quotient.mk (relations G)).comp (map f)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change Ideal.Quotient.mk (relations G)
        (map f (X (Sum.inl i) * X (Sum.inr i) - C (F i))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      simp only [map_sub, map_mul, map_X, map_C, hf]
      exact Ideal.subset_span (Set.mem_range_self i)
    exact h hx)

@[simp] theorem pairMap_mk (f : R →+* S) (hf : ∀ i, f (F i) = G i)
    (x : MvPolynomial (ι ⊕ ι) R) :
    pairMap f hf (Ideal.Quotient.mk (relations F) x) =
      Ideal.Quotient.mk (relations G) (map f x) := rfl

@[simp] theorem pairMap_p [Fintype ι] (f : R →+* S) (hf : ∀ i, f (F i) = G i)
    (β : ι → ℤ) : pairMap f hf (p F β) = p G β := by
  simp [p]

theorem pairMap_comp_apply (f : R →+* S) (g : S →+* T)
    (hf : ∀ i, f (F i) = G i) (hg : ∀ i, g (G i) = H i) (x : PairRing F) :
    pairMap g hg (pairMap f hf x) =
      pairMap (g.comp f) (F := F) (G := H) (fun i => by simp [hf, hg]) x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [pairMap_mk, map_map]

theorem pairMap_leftInverse (f : R →+* S) (g : S →+* R)
    (hf : ∀ i, f (F i) = G i) (hg : ∀ i, g (G i) = F i)
    (hgf : Function.LeftInverse g f) :
    Function.LeftInverse (pairMap g hg) (pairMap f hf) := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hid : g.comp f = RingHom.id R := RingHom.ext hgf
  simp only [pairMap_mk, map_map, hid, map_id]

/-- The isomorphism on pair quotients induced by a coefficient isomorphism. -/
def pairRingCongr (e : R ≃+* S) (he : ∀ i, e (F i) = G i) : PairRing F ≃+* PairRing G :=
  let f := pairMap e.toRingHom (F := F) (G := G) he
  let he' : ∀ i, e.symm.toRingHom (G i) = F i :=
    fun i => by rw [← he]; exact e.symm_apply_apply _
  { f with
    invFun := pairMap e.symm.toRingHom he'
    left_inv := pairMap_leftInverse _ _ he he' e.symm_apply_apply
    right_inv := pairMap_leftInverse _ _ he' he e.apply_symm_apply }

/-- The q slot is 0, y is 1, and the remaining r slots are s. -/
abbrev Slots (r : ℕ) := Fin (r + 1 + 1)

variable {r : ℕ}

/-- Normalised equations (2.2), with Aᵢⱼ the coefficients of Lᵢ(s)/cᵢ. -/
def axis (A : ι → Fin r → R) (t : R) (i : ι) : MvPolynomial (Slots r) R :=
  X 0 + C t * ∑ j, C (A i j) * X j.succ.succ

@[simp] theorem axis_zero (A : ι → Fin r → R) (i : ι) :
    axis A 0 i = X 0 := by simp [axis]

theorem map_axis (f : R →+* S) (A : ι → Fin r → R) (t : R) (i : ι) :
    map f (axis A t i) = axis (fun i j => f (A i j)) (f t) i := by
  simp [axis]

/-- The induced map on quotients from any map of coefficient rings. -/
def changeBase (f : R →+* S) (A : ι → Fin r → R) (t : R) :
    PairRing (axis A t) →+* PairRing (axis (fun i j => f (A i j)) (f t)) :=
  pairMap (map f) (map_axis f A t)

/-- Integral model before evaluating τ. -/
def family (A : ι → Fin r → R) : ι → MvPolynomial (Slots r) (Polynomial R) :=
  axis (fun i j => Polynomial.C (A i j)) Polynomial.X

/-- Evaluation at any t, including zero, without a denominator in τ. -/
def specialize (A : ι → Fin r → R) (t : R) :
    PairRing (family A) →+* PairRing (axis A t) :=
  pairMap (F := family A) (G := axis A t) (map (Polynomial.evalRingHom t)) (by
    intro i
    simp [family, map_axis])

/-- Keep q and y fixed and multiply only the transverse coordinates by u. -/
def stretch (u : R) (r : ℕ) :
    MvPolynomial (Slots r) R →ₐ[R] MvPolynomial (Slots r) R :=
  aeval (fun j : Slots r => if j.val < 2 then X j else C u * X j)

@[simp] theorem stretch_X (u : R) (j : Slots r) :
    stretch u r (X j) = if j.val < 2 then X j else C u * X j := by
  simp [stretch]

@[simp] theorem stretch_C (u a : R) :
    stretch u r (C a) = C a := by
  exact (stretch u r).commutes a

theorem stretch_axis (u : R) (A : ι → Fin r → R) (i : ι) :
    stretch u r (axis A 1 i) = axis A u i := by
  simp only [axis, map_add, map_mul, map_sum, stretch_X, stretch_C, map_one, one_mul]
  simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ite_true,
    show ∀ j : Fin r, ¬ j.val + 1 + 1 < 2 from fun _ => by omega, ite_false]
  rw [Finset.mul_sum]
  exact congrArg (X 0 + ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem stretch_comp (u v : R) (huv : v * u = 1) (r : ℕ) :
    (stretch u r).comp (stretch v r) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro j
  by_cases hj : j.val < 2
  · simp [hj]
  · simp only [AlgHom.comp_apply, stretch_X, ite_eq_right hj, map_mul, stretch_C, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, huv, map_one, one_mul]

def stretchEquiv (u : Rˣ) (r : ℕ) :
    MvPolynomial (Slots r) R ≃ₐ[R] MvPolynomial (Slots r) R :=
  AlgEquiv.ofAlgHom (stretch (u : R) r) (stretch (↑(u⁻¹) : R) r)
    (stretch_comp _ _ u.inv_val r) (stretch_comp _ _ u.val_inv r)

/-- Trivialisation for a unit parameter over a general base ring. -/
def puncturedEquiv (A : ι → Fin r → R) (u : Rˣ) :
    PairRing (axis A 1) ≃+* PairRing (axis A (u : R)) :=
  pairRingCongr (stretchEquiv u r).toRingEquiv (stretch_axis (u : R) A)

end Cutting.Degeneration

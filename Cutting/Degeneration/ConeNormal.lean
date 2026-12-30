module

public import Cutting.Degeneration.Cone
public import Cutting.Degeneration.NormalDescent
import Mathlib.Data.Fintype.Powerset
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Normality of the integral cone algebra

Recording all the defining inequalities embeds the labels as nonnegative
exponent vectors. If two vectors in the image differ by a nonnegative
vector, their difference comes from the difference of the original labels.
Consequently discarding the monomials outside the image is linear over
the cone ring. Projecting a polynomial quotient back to the cone ring
shows that the inclusion reflects divisibility. Normality now descends
from the polynomial ring.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

section Coordinates

variable {G σ : Type} [AddCommGroup G] [Finite σ]

/-- Values of the defining forms give an embedding into a free commutative
monoid whose image is closed under taking nonnegative differences. -/
theorem embedding_of_halfspaces (C : AddSubmonoid G) (f : σ → G →+ ℤ)
    (hC : ∀ x, x ∈ C ↔ ∀ i, 0 ≤ f i x) (hker : ∀ x, (∀ i, f i x = 0) → x = 0) :
    ∃ e : C →+ (σ →₀ ℕ), Function.Injective e ∧
      ∀ x y, e x + y ∈ Set.range e → y ∈ Set.range e := by
  let e : C →+ (σ →₀ ℕ) := {
    toFun x := Finsupp.equivFunOnFinite.symm fun i => (f i x.val).toNat
    map_zero' := by
      ext i
      change (f i 0).toNat = 0
      simp
    map_add' := by
      intro x y
      ext i
      change (f i (x.val + y.val)).toNat = (f i x.val).toNat + (f i y.val).toNat
      rw [map_add]
      have hx := (hC _).mp x.property i
      have hy := (hC _).mp y.property i
      omega }
  have he (x : C) (i : σ) : (e x i : ℤ) = f i x.val :=
    Int.toNat_of_nonneg ((hC _).mp x.property i)
  refine ⟨e, ?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hker
    intro i
    rw [map_sub, ← he x, ← he y, hxy, sub_self]
  · rintro x y ⟨z, hz⟩
    have hdiff (i : σ) : f i (z.val - x.val) = y i := by
      rw [map_sub, ← he z, ← he x, hz, add_apply, Nat.cast_add, add_sub_cancel_left]
    have hm : z.val - x.val ∈ C := (hC _).mpr fun i => by rw [hdiff]; exact Nat.cast_nonneg _
    refine ⟨⟨z.val - x.val, hm⟩, ?_⟩
    ext i
    exact Int.ofNat_inj.mp ((he _ i).trans (hdiff i))

end Coordinates

section Projection

open AddMonoidAlgebra

variable {K A B : Type} [CommRing K] [AddCommMonoid A] [AddCommMonoid B]
  (e : A →+ B) (hi : Function.Injective e)
  (hc : ∀ x y, e x + y ∈ Set.range e → y ∈ Set.range e)

include hc in
/-- The projection onto monomials in the image commutes with multiplication
by any element of the smaller monoid algebra. -/
theorem comapDomain_mapDomain_mul (u : AddMonoidAlgebra K A) (v : AddMonoidAlgebra K B) :
    comapDomain e hi (mapDomain e u * v) = u * comapDomain e hi v := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => rw [mapDomain_zero, zero_mul, comapDomain_zero, zero_mul]
  | add _ _ hu hw => rw [mapDomain_add, add_mul, comapDomain_add, hu, hw, add_mul]
  | single x r =>
    rw [mapDomain_single]
    induction v using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, comapDomain_zero, mul_zero]
    | add _ _ hv hw => rw [mul_add, comapDomain_add, hv, hw, comapDomain_add, mul_add]
    | single y s =>
      rw [single_mul_single]
      by_cases h : y ∈ Set.range e
      · obtain ⟨z, rfl⟩ := h
        rw [← map_add, comapDomain_single_map, comapDomain_single_map, single_mul_single]
      · rw [comapDomain_single_of_notMem_range (fun hxy => h (hc x y hxy)),
          comapDomain_single_of_notMem_range h, mul_zero]

include hi hc in
/-- A polynomial quotient can be replaced by its projection to the original
monoid algebra, so divisibility can be checked after the embedding. -/
theorem mapDomain_reflects_dvd (u v : AddMonoidAlgebra K A)
    (h : mapDomainRingHom K e u ∣ mapDomainRingHom K e v) : u ∣ v := by
  obtain ⟨w, hw⟩ := h
  change mapDomain e v = mapDomain e u * w at hw
  refine ⟨comapDomain e hi w, ?_⟩
  rw [← comapDomain_mapDomain_mul e hi hc, ← hw]
  clear hw
  induction v using AddMonoidAlgebra.induction_linear with
  | zero => rw [mapDomain_zero, comapDomain_zero]
  | add _ _ hv hw => rw [mapDomain_add, comapDomain_add, ← hv, ← hw]
  | single x r => rw [mapDomain_single, comapDomain_single_map]

end Projection

section Labels

variable {ι M : Type} [Fintype ι] [AddCommGroup M]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℤ) (n : ℕ)

/-- The degree, retained powers and subset inequalities form a finite set
of coordinates. The singleton inequalities recover the original weights. -/
theorem labelCone_embedding (hL : Function.Injective L) :
    ∃ e : labelCone L lam d n →+ ((Unit ⊕ Fin n ⊕ Finset ι) →₀ ℕ),
      Function.Injective e ∧ ∀ x y, e x + y ∈ Set.range e → y ∈ Set.range e := by
  let f : Unit ⊕ Fin n ⊕ Finset ι → Label M n →+ ℤ :=
    Sum.elim (fun _ => AddMonoidHom.fst _ _) (Sum.elim
      (fun j => (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) j).comp
        ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
      (labelHalfspace L lam d))
  apply embedding_of_halfspaces _ f
  · intro p
    rw [mem_labelCone_halfspaces]
    constructor
    · rintro ⟨hm, hk, hI⟩ (_ | j | I)
      · exact hm
      · exact hk j
      · exact hI I
    · intro h
      exact ⟨h (.inl ()), fun j => h (.inr (.inl j)), fun I => h (.inr (.inr I))⟩
  · intro p hp
    have hm : p.1 = 0 := hp (.inl ())
    have hk : p.2.2 = 0 := funext fun j => hp (.inr (.inl j))
    refine Prod.ext hm (Prod.ext (hL ?_) hk)
    change L p.2.1 = L 0
    rw [map_zero]
    funext i
    have hi : labelHalfspace L lam d {i} p = 0 := hp (.inr (.inr {i}))
    simpa [labelHalfspace, labelWeight, hm, hk] using hi

end Labels

variable {ι M : Type} [Fintype ι] [AddCommGroup M] (K : Type) [Field K]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℤ) (n : ℕ)

/-- The central monomials embed in a polynomial domain. -/
theorem labelCone_domain (hL : Function.Injective L) :
    IsDomain (AddMonoidAlgebra K (labelCone L lam d n)) := by
  obtain ⟨e, hi, _⟩ := labelCone_embedding L lam d n hL
  let σ := Unit ⊕ Fin n ⊕ Finset ι
  let _ : IsDomain (AddMonoidAlgebra K (σ →₀ ℕ)) := inferInstanceAs (IsDomain (MvPolynomial σ K))
  exact Function.Injective.isDomain (AddMonoidAlgebra.mapDomainRingHom K e)
    (AddMonoidAlgebra.mapDomain_injective hi)

/-- The label algebra is integrally closed in its fraction field. -/
theorem labelCone_normal (hL : Function.Injective L) :
    IsIntegrallyClosed (AddMonoidAlgebra K (labelCone L lam d n)) := by
  obtain ⟨e, hi, hc⟩ := labelCone_embedding L lam d n hL
  let σ := Unit ⊕ Fin n ⊕ Finset ι
  let _ := labelCone_domain K L lam d n hL
  let _ : IsDomain (AddMonoidAlgebra K (σ →₀ ℕ)) := inferInstanceAs (IsDomain (MvPolynomial σ K))
  let _ : IsIntegrallyClosed (AddMonoidAlgebra K (σ →₀ ℕ)) :=
    inferInstanceAs (IsIntegrallyClosed (MvPolynomial σ K))
  exact isIntegrallyClosed_of_reflects_dvd (AddMonoidAlgebra.mapDomainRingHom K e)
    (AddMonoidAlgebra.mapDomain_injective hi) (mapDomain_reflects_dvd e hi hc)

end Cutting.Degeneration

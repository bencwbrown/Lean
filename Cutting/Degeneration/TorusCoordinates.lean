module

public import Cutting.Degeneration.Cone
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Characters on the open torus

An interior lattice point shifts every lattice vector into the cone after
enough additions. In a fixed tensor degree the other coordinates already
distinguish all labels. Together these facts describe the effect of forgetting
the degree tag on a homogeneous fraction.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {ι M : Type} [Fintype ι] [AddCommGroup M]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℤ) (n : ℕ)

omit [Fintype ι] in
/-- Strict positivity for each of the finitely many defining inequalities. -/
def StrictLabel (p : labelCone L lam d n) : Prop :=
  0 < p.val.1 ∧ (∀ j, 0 < p.val.2.2 j) ∧ ∀ I, 0 < labelHalfspace L lam d I p.val

/-- A sufficiently large translate by a strict label lies in the cone. -/
theorem strictLabel_cofinal (p : labelCone L lam d n) (hp : StrictLabel L lam d n p)
    (b : Label M n) :
    ∃ N : ℕ, ∀ r ≥ N, r • p.val + b ∈ labelCone L lam d n := by
  let k (j : Fin n) := (-b.2.2 j).toNat
  let h (I : Finset ι) := (-labelHalfspace L lam d I b).toNat
  refine ⟨(-b.1).toNat + Finset.univ.sup k + Finset.univ.sup h, ?_⟩
  intro r hr
  have shift (a c : ℤ) (ha : 0 < a) (hc : (-c).toNat ≤ r) : 0 ≤ r • a + c := by
    rw [nsmul_eq_mul]
    have : (r : ℤ) ≤ r * a := le_mul_of_one_le_right (by omega) (by omega)
    omega
  rw [mem_labelCone_halfspaces]
  refine ⟨shift _ _ hp.1 (by omega), fun j => shift _ _ (hp.2.1 j) ?_, fun I => ?_⟩
  · have hj := Finset.le_sup (f := k) (Finset.mem_univ j)
    change k j ≤ r
    omega
  · rw [map_add, map_nsmul]
    apply shift _ _ (hp.2.2 I)
    have hi := Finset.le_sup (f := h) (Finset.mem_univ I)
    change h I ≤ r
    omega

/-- After clearing a power of the chosen homogeneous denominator, every
character occurs as a monomial of the required numerator degree. -/
theorem strictLabel_numerator (p : labelCone L lam d n) (hp : StrictLabel L lam d n p)
    (z : M × (Fin n → ℤ)) :
    ∃ (r : ℕ) (a : labelCone L lam d n),
      a.val.1.toNat = r • p.val.1.toNat ∧ a.val.2 = z + r • p.val.2 := by
  obtain ⟨r, hr⟩ := strictLabel_cofinal L lam d n p hp (0, z)
  have ha := hr r le_rfl
  refine ⟨r, ⟨_, ha⟩, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg ((mem_labelCone_halfspaces _ _ _ _).mp ha).1,
      smul_eq_mul, Nat.cast_mul, Int.toNat_of_nonneg hp.1.le]
    change r • p.val.1 + (0 : ℤ) = _
    rw [add_zero, nsmul_eq_mul]
  · exact add_comm _ _

/-- Forget the tensor degree, retaining residual weights and all free exponents. -/
def torusExponent : labelCone L lam d n →+ M × (Fin n → ℤ) :=
  (AddMonoidHom.snd _ _).comp (labelCone L lam d n).subtype

omit [Fintype ι] in
theorem torusExponent_injOn (m : ℕ) :
    Set.InjOn (torusExponent L lam d n) {a | a.val.1.toNat = m} := by
  intro a ha b hb he
  change a.val.1.toNat = m at ha
  change b.val.1.toNat = m at hb
  have ha' := ((mem_labelCone_halfspaces _ _ _ _).mp a.property).1
  have hb' := ((mem_labelCone_halfspaces _ _ _ _).mp b.property).1
  exact Subtype.ext (Prod.ext (by omega) he)

variable (K : Type) [CommRing K]

/-- The monomial map from the cone algebra to the character algebra. -/
def torusMap : AddMonoidAlgebra K (labelCone L lam d n) →ₐ[K]
    AddMonoidAlgebra K (M × (Fin n → ℤ)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (torusExponent L lam d n)

omit [Fintype ι] in
theorem torusMap_single (a : labelCone L lam d n) (c : K) :
    torusMap L lam d n K (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single a.val.2 c :=
  AddMonoidAlgebra.mapDomain_single (f := torusExponent L lam d n)

omit [Fintype ι] in
theorem torusMap_unit (p : labelCone L lam d n) :
    IsUnit (torusMap L lam d n K (AddMonoidAlgebra.single p 1)) := by
  rw [torusMap_single]
  apply IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-p.val.2) 1)
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
  rfl

variable (𝒞 : ℕ → Submodule K (AddMonoidAlgebra K (labelCone L lam d n)))
  (h𝒞 : ∀ m x, x ∈ 𝒞 m ↔ ∀ a, x.coeff a ≠ 0 → a.val.1.toNat = m)

omit [Fintype ι] in
include h𝒞 in
theorem cone_single_mem (a : labelCone L lam d n) (c : K) :
    AddMonoidAlgebra.single a c ∈ 𝒞 a.val.1.toNat := by
  rw [h𝒞]
  intro b hb
  have he : b = a := by
    by_contra h
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h] at hb
    exact hb rfl
  exact he ▸ rfl

omit [Fintype ι] in
include h𝒞 in
/-- Forgetting the degree is injective on each individual grade. -/
theorem torusMap_injOn (m : ℕ) :
    Set.InjOn (torusMap L lam d n K) (𝒞 m : Set (AddMonoidAlgebra K (labelCone L lam d n))) := by
  intro u hu v hv he
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.mapDomain_injOn _ (torusExponent_injOn L lam d n m)
  · exact fun a ha => (h𝒞 m u).mp hu a (Finsupp.mem_support_iff.mp ha)
  · exact fun a ha => (h𝒞 m v).mp hv a (Finsupp.mem_support_iff.mp ha)
  · exact congrArg AddMonoidAlgebra.coeff he

end Cutting.Degeneration

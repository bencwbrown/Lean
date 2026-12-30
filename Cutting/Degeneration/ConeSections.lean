module

public import Cutting.Degeneration.TorusCoordinates
public import Cutting.Degeneration.ConeGrading
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Laurent sections of the central cone

Fix a homogeneous degree. Forgetting the degree exhibits its monomials as
Laurent characters on the dense torus. To detect a missing exponent, move
from a strict label towards the exponent until reaching a wall of the cone.
A denominator on this wall cannot clear the offending inequality. Taking a
common multiple of the test degrees for the finitely many walls lets us use
only charts of a single degree, uniformly for all Laurent polynomials and
all nonnegative degrees of sections.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open AddMonoidAlgebra

variable {ι M : Type} [Fintype ι] [AddCommGroup M]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℤ) (n : ℕ)

private def wall : Fin n ⊕ Finset ι → Label M n →+ ℤ :=
  Sum.elim (fun j => (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) j).comp
    ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))) (labelHalfspace L lam d)

omit [Fintype ι] in
private theorem mem_iff_wall (a : Label M n) :
    a ∈ labelCone L lam d n ↔ 0 ≤ a.1 ∧ ∀ i, 0 ≤ wall L lam d n i a := by
  constructor
  · rintro ⟨ha, hk, hI⟩
    exact ⟨ha, fun i => Sum.casesOn i hk hI⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun j => h (.inl j), fun I => h (.inr I)⟩

variable (p : labelCone L lam d n) (hp : StrictLabel L lam d n p)

include hp in
/-- A nonnegative-degree point outside the cone violates a wall on which some
positive-degree integral label lies. We move from the interior label towards
the point up to the first wall, then clear the denominator. -/
private theorem first_wall (b : Label M n) (hb : 0 ≤ b.1) (hc : b ∉ labelCone L lam d n) :
    ∃ i, wall L lam d n i b < 0 ∧
      ∃ a : labelCone L lam d n, 0 < a.val.1 ∧ wall L lam d n i a.val = 0 := by
  classical
  let w := wall L lam d n
  have hpos (i) : 0 < w i p.val := Sum.casesOn i hp.2.1 hp.2.2
  obtain ⟨j, hj⟩ : ∃ j, w j b < 0 := by
    by_contra! h
    exact hc ((mem_iff_wall L lam d n b).mpr ⟨hb, h⟩)
  let t (i) : ℝ := (-(w i b) : ℤ) / (w i p.val : ℝ)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ t ⟨j, Finset.mem_univ j⟩
  have hcross (k) : (-w k b) * w i p.val ≤ (-w i b) * w k p.val := by
    have h := (div_le_div_iff₀ (Int.cast_pos.mpr (hpos k) : (0 : ℝ) < w k p.val)
      (Int.cast_pos.mpr (hpos i) : (0 : ℝ) < w i p.val)).mp (hi k (Finset.mem_univ _))
    exact_mod_cast h
  have hi' : 0 < -w i b := pos_of_mul_pos_left
    ((mul_pos (neg_pos.mpr hj) (hpos i)).trans_le (hcross j)) (hpos j).le
  let a := (-w i b) • p.val + w i p.val • b
  have ha : 0 < a.1 := by
    change 0 < (-w i b) • p.val.1 + w i p.val • b.1
    simp only [zsmul_eq_mul, Int.cast_id]
    exact add_pos_of_pos_of_nonneg (mul_pos hi' hp.1) (mul_nonneg (hpos i).le hb)
  have he (k) : w k a = (-w i b) * w k p.val + w i p.val * w k b := by
    simp only [a, map_add, map_zsmul, zsmul_eq_mul, Int.cast_id]
  have ha' : a ∈ labelCone L lam d n := by
    refine (mem_iff_wall L lam d n a).mpr ⟨ha.le, fun k => ?_⟩
    change 0 ≤ w k a
    rw [he]
    linarith only [hcross k]
  refine ⟨i, neg_pos.mp hi', ⟨a, ha'⟩, ha, ?_⟩
  change w i a = 0
  rw [he]
  linarith

omit [Fintype ι] in
private theorem wall_obstructs (b : Label M n) (a : labelCone L lam d n)
    (i : Fin n ⊕ Finset ι) (hb : wall L lam d n i b < 0)
    (ha : wall L lam d n i a.val = 0) (l : ℕ) :
    b + l • a.val ∉ labelCone L lam d n := by
  intro h
  have hi := ((mem_iff_wall L lam d n _).mp h).2 i
  rw [map_add, map_nsmul, ha, smul_zero, add_zero] at hi
  exact hb.not_ge hi

include hp in
/-- A monomial of nonnegative degree belongs to the cone exactly when a
power of the chart denominator clears it on every positive monomial chart. -/
theorem mem_labelCone_iff_charts (b : Label M n) (hb : 0 ≤ b.1) :
    b ∈ labelCone L lam d n ↔
      ∀ a : labelCone L lam d n, 0 < a.val.1 → ∃ l : ℕ, b + l • a.val ∈ labelCone L lam d n := by
  constructor
  · exact fun h _ _ => ⟨0, by simpa using h⟩
  · intro h
    by_contra hc
    obtain ⟨i, hi, a, ha, hia⟩ := first_wall L lam d n p hp b hb hc
    obtain ⟨l, hl⟩ := h a ha
    exact wall_obstructs L lam d n b a i hi hia l hl

include hp in
/-- The finitely many walls meeting positive degree each admit one integral
test label. Any common multiple of these degrees suffices, uniformly in the
degree of the section being tested. -/
theorem exists_cone_chart_degree :
    ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, 0 < N → D ∣ N → ∀ b : Label M n, 0 ≤ b.1 →
      (b ∈ labelCone L lam d n ↔ ∀ a : labelCone L lam d n, a.val.1.toNat = N →
        ∃ l : ℕ, b + l • a.val ∈ labelCone L lam d n) := by
  classical
  let W := {i : Fin n ⊕ Finset ι //
    ∃ a : labelCone L lam d n, 0 < a.val.1 ∧ wall L lam d n i a.val = 0}
  choose q hq hw using fun i : W => i.property
  let e (i : W) := (q i).val.1.toNat
  have he (i : W) : 0 < e i := by
    have := hq i
    dsimp only [e]
    omega
  refine ⟨∏ i, e i, Finset.prod_pos fun i _ => he i, ?_⟩
  intro N _ hN b hb
  constructor
  · exact fun h _ _ => ⟨0, by simpa using h⟩
  · intro h
    by_contra hc
    obtain ⟨i, hi, hi'⟩ := first_wall L lam d n p hp b hb hc
    let j : W := ⟨i, hi'⟩
    obtain ⟨s, hs⟩ := (Finset.dvd_prod_of_mem e (Finset.mem_univ j)).trans hN
    let a := s • q j
    have ha : a.val.1.toNat = N := by
      change (coneDegree L lam d n) (s • q j) = N
      rw [map_nsmul, smul_eq_mul, mul_comm]
      exact hs.symm
    have hia : wall L lam d n i a.val = 0 := by
      change wall L lam d n j.val (s • (q j).val) = 0
      rw [map_nsmul, hw, smul_zero]
    obtain ⟨l, hl⟩ := h a ha
    exact wall_obstructs L lam d n b a i hi hia l hl

variable (K : Type) [CommRing K]

omit [Fintype ι] in
/-- The image of the homogeneous piece after forgetting the degree consists
of the Laurent polynomials supported on the corresponding integral slice. -/
theorem torusMap_coneGrade_iff (r : ℕ) (F : AddMonoidAlgebra K (M × (Fin n → ℤ))) :
    (∃ x ∈ coneGrade L lam d n K r, torusMap L lam d n K x = F) ↔
      ∀ v, F.coeff v ≠ 0 → ((r : ℤ), v) ∈ labelCone L lam d n := by
  constructor
  · rintro ⟨x, hx, rfl⟩ v hv
    have hs : v ∈ torusExponent L lam d n '' (x.coeff.support : Set _) := by
      by_contra h
      exact hv (Finsupp.mapDomain_of_notMem_image_support h)
    obtain ⟨a, ha, rfl⟩ := hs
    have hr := (mem_coneGrade L lam d n K r x).mp hx a (Finsupp.mem_support_iff.mp ha)
    rw [← hr, Int.toNat_of_nonneg ((mem_labelCone_halfspaces _ _ _ _).mp a.property).1]
    exact a.property
  · intro h
    change F ∈ (coneGrade L lam d n K r).map (torusMap L lam d n K).toLinearMap
    rw [← AddMonoidAlgebra.sum_coeff_single F, Finsupp.sum]
    apply Submodule.sum_mem
    intro v hv
    let a : labelCone L lam d n := ⟨((r : ℤ), v), h v (Finsupp.mem_support_iff.mp hv)⟩
    refine ⟨single a (F.coeff v), ?_, torusMap_single L lam d n K a _⟩
    have ha : a.val.1.toNat = r := Int.toNat_natCast _
    exact ha ▸ cone_single_mem L lam d n K _ (mem_coneGrade L lam d n K) a _

omit [Fintype ι] in
/-- Clearing a monomial denominator shifts each exponent by the same amount.
Distinct Laurent characters stay distinct, even over a ring with zero divisors. -/
private theorem cone_sections_iff (P : labelCone L lam d n → Prop)
    (deg : labelCone L lam d n → ℕ)
    (hdeg : ∀ a, P a → a.val.1.toNat = deg a)
    (htest : ∀ b : Label M n, 0 ≤ b.1 → (b ∈ labelCone L lam d n ↔
      ∀ a, P a → ∃ l : ℕ, b + l • a.val ∈ labelCone L lam d n))
    (r : ℕ) (F : AddMonoidAlgebra K (M × (Fin n → ℤ))) :
    (∃ x ∈ coneGrade L lam d n K r, torusMap L lam d n K x = F) ↔
      ∀ a, P a → ∃ l : ℕ, ∃ x ∈ coneGrade L lam d n K (r + l * deg a),
        torusMap L lam d n K x = F * torusMap L lam d n K (single a 1) ^ l := by
  constructor
  · rintro ⟨x, hx, rfl⟩ a _
    exact ⟨0, x, by simpa using hx, by simp⟩
  · intro h
    rw [torusMap_coneGrade_iff]
    intro v hv
    refine (htest ((r : ℤ), v) (Nat.cast_nonneg r)).mpr fun a ha => ?_
    obtain ⟨l, hl⟩ := h a ha
    rw [torusMap_coneGrade_iff, torusMap_single, single_pow, one_pow] at hl
    have hs := hl (v + l • a.val.2) (by rw [coeff_mul_single_add, mul_one]; exact hv)
    rw [Nat.cast_add, Nat.cast_mul, ← hdeg a ha,
      Int.toNat_of_nonneg ((mem_labelCone_halfspaces _ _ _ _).mp a.property).1,
      ← nsmul_eq_mul] at hs
    exact ⟨l, hs⟩

include hp in
/-- Regularity of a Laurent expression on every positive monomial chart
characterises the image of the original homogeneous piece. -/
theorem torusMap_coneGrade_iff_charts (r : ℕ) (F : AddMonoidAlgebra K (M × (Fin n → ℤ))) :
    (∃ x ∈ coneGrade L lam d n K r, torusMap L lam d n K x = F) ↔
      ∀ a : labelCone L lam d n, 0 < a.val.1 →
        ∃ l : ℕ, ∃ x ∈ coneGrade L lam d n K (r + l * a.val.1.toNat),
          torusMap L lam d n K x = F * torusMap L lam d n K (single a 1) ^ l :=
  cone_sections_iff L lam d n K (fun a => 0 < a.val.1) (fun a => a.val.1.toNat)
    (fun _ _ => rfl) (mem_labelCone_iff_charts L lam d n p hp) r F

include hp in
/-- For sufficiently divisible N it suffices to test the monomial charts
of degree N alone. The same N works for every nonnegative tensor degree. -/
theorem exists_cone_section_degree :
    ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, 0 < N → D ∣ N →
      ∀ (r : ℕ) (F : AddMonoidAlgebra K (M × (Fin n → ℤ))),
        (∃ x ∈ coneGrade L lam d n K r, torusMap L lam d n K x = F) ↔
          ∀ a : labelCone L lam d n, a.val.1.toNat = N →
            ∃ l : ℕ, ∃ x ∈ coneGrade L lam d n K (r + l * N),
              torusMap L lam d n K x = F * torusMap L lam d n K (single a 1) ^ l := by
  obtain ⟨D, hD, H⟩ := exists_cone_chart_degree L lam d n p hp
  exact ⟨D, hD, fun N hN hd => cone_sections_iff L lam d n K
    (fun a => a.val.1.toNat = N) (fun _ => N) (fun _ h => h) (H N hN hd)⟩

end Cutting.Degeneration

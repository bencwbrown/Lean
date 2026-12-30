module

public import Cutting.Degeneration.Regular
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Central moments and radial rescaling

Theorem 3.1 and Remark 3.2. Here `t` denotes the squared modulus of the
complex central coordinate, not the deformation parameter. We calculate
the sum of the half squared moduli of the w-coordinates, its value at the
centre, and its increase, the scalar disc-area expression of Remark 3.2.

The square root is constructed from completeness, using only the ordered
field of reals. This keeps the scalar results independent of calculus.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open Cutting.Hypertoric

theorem nonneg_root_exists {x : ℝ} (hx : 0 ≤ x) :
    ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = x := by
  let S : Set ℝ := {r | 0 ≤ r ∧ r ^ 2 ≤ x}
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hx⟩
  have hb : BddAbove S := by
    refine ⟨x + 1, ?_⟩
    intro r hr
    exact (sq_le_sq₀ hr.1 (by linarith : 0 ≤ x + 1)).mp
      (hr.2.trans (by nlinarith [sq_nonneg x]))
  obtain ⟨r, hr⟩ := Real.exists_isLUB ⟨_, h0⟩ hb
  have hpos : 0 ≤ r := hr.1 h0
  refine ⟨r, hpos, le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨s, hs, hxs, hsr⟩ := exists_pow_btwn (n := 2) two_ne_zero h (hx.trans_lt h)
    have hu : s ∈ upperBounds S := fun _ ha =>
      (sq_le_sq₀ ha.1 hs.le).mp (ha.2.trans hxs.le)
    exact ((sq_lt_sq₀ hs.le hpos).mp hsr).not_ge (hr.2 hu)
  · by_contra! h
    obtain ⟨s, hs, hrs, hsx⟩ := exists_pow_btwn (n := 2) two_ne_zero h
      ((sq_nonneg _).trans_lt h)
    exact ((sq_lt_sq₀ hpos hs.le).mp hrs).not_ge (hr.1 (show s ∈ S from ⟨hs.le, hsx.le⟩))

/-- The nonnegative square root, extended by zero for negative arguments. -/
def radialSqrt (x : ℝ) : ℝ := (nonneg_root_exists (le_max_left 0 x)).choose

theorem radialSqrt_nonneg (x : ℝ) : 0 ≤ radialSqrt x :=
  (nonneg_root_exists (le_max_left 0 x)).choose_spec.1

theorem radialSqrt_sq {x : ℝ} (hx : 0 ≤ x) : radialSqrt x ^ 2 = x :=
  (nonneg_root_exists (le_max_left 0 x)).choose_spec.2.trans (max_eq_right hx)

theorem radialSqrt_sq_abs (x : ℝ) : radialSqrt (x ^ 2) = |x| :=
  (sq_eq_sq₀ (radialSqrt_nonneg _) (abs_nonneg _)).mp
    ((radialSqrt_sq (sq_nonneg x)).trans (sq_abs x).symm)

private theorem root_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    radialSqrt x < radialSqrt y := by
  apply (sq_lt_sq₀ (radialSqrt_nonneg _) (radialSqrt_nonneg _)).mp
  rwa [radialSqrt_sq hx, radialSqrt_sq (hx.trans hxy.le)]

/-- Contribution of one coordinate pair at squared radius t. -/
def pairMoment (l : ℝ) (c : ℂ) (t : ℝ) : ℝ :=
  (radialSqrt (l ^ 2 + Complex.normSq c * t) - l) / 2

/-- Solve the moment difference and product equations without assuming a
nonzero entry. This includes points on the arrangement and at the centre. -/
theorem pairMoment_eq {a b l t : ℝ} {c : ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : a - b = l)
    (hp : 4 * a * b = Complex.normSq c * t) :
    pairMoment l c t = b := by
  have he : l ^ 2 + Complex.normSq c * t = (a + b) ^ 2 := by
    rw [← hp, ← hm]
    ring
  rw [pairMoment, he, radialSqrt_sq_abs, abs_of_nonneg (add_nonneg ha hb)]
  linarith

@[simp] theorem pairMoment_zero (l : ℝ) (c : ℂ) : pairMoment l c 0 = max 0 (-l) := by
  rw [pairMoment, mul_zero, add_zero, radialSqrt_sq_abs]
  rcases le_total 0 l with h | h
  · rw [abs_of_nonneg h, max_eq_left (neg_nonpos.mpr h)]
    ring
  · rw [abs_of_nonpos h, max_eq_right (neg_nonneg.mpr h)]
    ring

private theorem radicand_nonneg (l : ℝ) (c : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ l ^ 2 + Complex.normSq c * t :=
  add_nonneg (sq_nonneg _) (mul_nonneg (Complex.normSq_nonneg _) ht)

theorem pairMoment_strictMono (l : ℝ) {c : ℂ} (hc : c ≠ 0) :
    StrictMonoOn (pairMoment l c) (Set.Ici 0) := by
  intro s hs t _ hst
  have h := root_lt (radicand_nonneg l c hs)
    (add_lt_add_right (mul_lt_mul_of_pos_left hst (Complex.normSq_pos.mpr hc)) _)
  unfold pairMoment
  linarith

theorem pairMoment_nonneg (l : ℝ) (c : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ pairMoment l c t := by
  have h : |l| ≤ radialSqrt (l ^ 2 + Complex.normSq c * t) := by
    apply (sq_le_sq₀ (abs_nonneg l) (radialSqrt_nonneg _)).mp
    rw [sq_abs, radialSqrt_sq (radicand_nonneg l c ht)]
    exact le_add_of_nonneg_right (mul_nonneg (Complex.normSq_nonneg _) ht)
  exact div_nonneg (sub_nonneg.mpr ((le_abs_self l).trans h)) zero_le_two

variable {ι : Type*} [Fintype ι]

/-- Sum of the w-moments for the fixed residual value. -/
def centralMoment (ℓ : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℝ :=
  ∑ i, pairMoment (ℓ i) (c i) t

theorem centralMoment_eq {ℓ : ι → ℝ} {c z w : ι → ℂ} {q : ℂ}
    (hm : ∀ i, coordMoment (z i) - coordMoment (w i) = ℓ i)
    (hp : ∀ i, z i * w i = c i * q) :
    centralMoment ℓ c (Complex.normSq q) = ∑ i, coordMoment (w i) := by
  refine Finset.sum_congr rfl fun i _ => pairMoment_eq
    (coordMoment_nonneg _) (coordMoment_nonneg _) (hm i) ?_
  rw [← Complex.normSq_mul, ← hp i, Complex.normSq_mul, coordMoment, coordMoment]
  ring

@[simp] theorem centralMoment_zero (ℓ : ι → ℝ) (c : ι → ℂ) :
    centralMoment ℓ c 0 = realSlack ℓ := by
  simp [centralMoment, realSlack]

theorem centralMoment_strictMono [Nonempty ι] (ℓ : ι → ℝ) {c : ι → ℂ}
    (hc : ∀ i, c i ≠ 0) : StrictMonoOn (centralMoment ℓ c) (Set.Ici 0) := by
  intro s hs t ht hst
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    pairMoment_strictMono _ (hc i) hs ht hst

/-- The increase in moment from the centre to the boundary of the disc. -/
def discArea (ℓ : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℝ :=
  centralMoment ℓ c t - realSlack ℓ

@[simp] theorem discArea_zero (ℓ : ι → ℝ) (c : ι → ℂ) : discArea ℓ c 0 = 0 := by
  simp [discArea]

theorem discArea_strictMono [Nonempty ι] (ℓ : ι → ℝ) {c : ι → ℂ}
    (hc : ∀ i, c i ≠ 0) : StrictMonoOn (discArea ℓ c) (Set.Ici 0) :=
  fun _ hs _ ht hst => sub_lt_sub_right (centralMoment_strictMono ℓ hc hs ht hst) _

/-- The rationalised expression, defined even at zero on a regular level. -/
def radialScaleSq (ℓ : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℝ :=
  ∑ i, Complex.normSq (c i) /
    (radialSqrt ((ℓ i) ^ 2 + Complex.normSq (c i) * t) + |ℓ i|)

theorem radialScaleSq_pos [Nonempty ι] {ℓ : ι → ℝ} {c : ι → ℂ}
    (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0) (t : ℝ) : 0 < radialScaleSq ℓ c t :=
  Finset.sum_pos (fun i _ => div_pos (Complex.normSq_pos.mpr (hc i))
    (add_pos_of_nonneg_of_pos (radialSqrt_nonneg _) (abs_pos.mpr (hl i)))) Finset.univ_nonempty

theorem radialScaleSq_zero (ℓ : ι → ℝ) (c : ι → ℂ) :
    radialScaleSq ℓ c 0 = ∑ i, Complex.normSq (c i) / (2 * |ℓ i|) := by
  simp [radialScaleSq, radialSqrt_sq_abs, two_mul]

private theorem rationalise {l t : ℝ} (c : ℂ) (hl : l ≠ 0) (ht : 0 ≤ t) :
    Complex.normSq c / (radialSqrt (l ^ 2 + Complex.normSq c * t) + |l|) * t =
    2 * (pairMoment l c t - pairMoment l c 0) := by
  have hden := add_pos_of_nonneg_of_pos
    (radialSqrt_nonneg (l ^ 2 + Complex.normSq c * t)) (abs_pos.mpr hl)
  rw [← mul_div_right_comm, div_eq_iff hden.ne', pairMoment, pairMoment,
    mul_zero, add_zero, radialSqrt_sq_abs]
  nlinarith only [radialSqrt_sq (radicand_nonneg l c ht), sq_abs l]

/-- The disc-area identity in a form valid at zero as well. -/
theorem radialScaleSq_mul {ℓ : ι → ℝ} (c : ι → ℂ) (hl : ∀ i, ℓ i ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : radialScaleSq ℓ c t * t = 2 * discArea ℓ c t := by
  rw [discArea, ← centralMoment_zero ℓ c, centralMoment, centralMoment,
    ← Finset.sum_sub_distrib, Finset.mul_sum, radialScaleSq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => rationalise _ (hl i) ht

theorem radialScaleSq_eq_div {ℓ : ι → ℝ} (c : ι → ℂ) (hl : ∀ i, ℓ i ≠ 0)
    {t : ℝ} (ht : 0 < t) : radialScaleSq ℓ c t = 2 * discArea ℓ c t / t :=
  (eq_div_iff ht.ne').mpr (radialScaleSq_mul c hl ht.le)

/-- An explicit upper bound on a squared radius needed to exceed any
specified moment. One nonzero axial coefficient suffices for growth. -/
theorem centralMoment_unbounded [Nonempty ι] (ℓ : ι → ℝ) {c : ι → ℂ}
    (hc : ∀ i, c i ≠ 0) (D : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ D < centralMoment ℓ c t := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let t := (2 * D + ℓ i + 1) ^ 2 / Complex.normSq (c i)
  have hi := Complex.normSq_pos.mpr (hc i)
  have ht : 0 ≤ t := div_nonneg (sq_nonneg _) hi.le
  refine ⟨t, ht, ?_⟩
  have hle : pairMoment (ℓ i) (c i) t ≤ centralMoment ℓ c t :=
    Finset.single_le_sum (f := fun j => pairMoment (ℓ j) (c j) t)
      (fun _ _ => pairMoment_nonneg _ _ ht) (Finset.mem_univ i)
  apply lt_of_lt_of_le _ hle
  have h : |2 * D + ℓ i + 1| ≤ radialSqrt ((ℓ i) ^ 2 + Complex.normSq (c i) * t) := by
    apply (sq_le_sq₀ (abs_nonneg _) (radialSqrt_nonneg _)).mp
    rw [sq_abs, radialSqrt_sq (radicand_nonneg _ _ ht)]
    dsimp [t]
    rw [mul_div_cancel₀ _ hi.ne']
    exact le_add_of_nonneg_left (sq_nonneg _)
  unfold pairMoment
  linarith [(le_abs_self _).trans h]

/-- A one-sided modulus estimate, uniform in the initial squared radius.
It holds also when the residual value lies on an arrangement hyperplane. -/
theorem centralMoment_increment (ℓ : ι → ℝ) (c : ι → ℂ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    centralMoment ℓ c t - centralMoment ℓ c s ≤
      (∑ i, radialSqrt (Complex.normSq (c i)) / 2) * radialSqrt (t - s) := by
  rw [centralMoment, centralMoment, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  let u := (ℓ i) ^ 2 + Complex.normSq (c i) * s
  let v := (ℓ i) ^ 2 + Complex.normSq (c i) * t
  let a := radialSqrt (Complex.normSq (c i)) * radialSqrt (t - s)
  have ha : 0 ≤ a := mul_nonneg (radialSqrt_nonneg _) (radialSqrt_nonneg _)
  have ha2 : a ^ 2 = Complex.normSq (c i) * (t - s) := by
    dsimp [a]
    rw [mul_pow, radialSqrt_sq (Complex.normSq_nonneg _),
      radialSqrt_sq (sub_nonneg.mpr hst)]
  have hsq : v = u + a ^ 2 := by rw [ha2]; dsimp [v, u]; ring
  have hh : radialSqrt v ≤ radialSqrt u + a := by
    apply (sq_le_sq₀ (radialSqrt_nonneg _) (add_nonneg (radialSqrt_nonneg _) ha)).mp
    rw [radialSqrt_sq (show 0 ≤ v from radicand_nonneg _ _ (hs.trans hst))]
    have hu : radialSqrt u ^ 2 = u := radialSqrt_sq (radicand_nonneg _ _ hs)
    nlinarith only [hu, hsq, mul_nonneg (radialSqrt_nonneg u) ha]
  dsimp [v, u, a] at hh
  unfold pairMoment
  linarith only [hh]

/-- A direct epsilon-delta inequality for the scalar central moment. -/
theorem centralMoment_modulus (ℓ : ι → ℝ) (c : ι → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t - s < δ →
      centralMoment ℓ c t - centralMoment ℓ c s < ε := by
  let A := ∑ i, radialSqrt (Complex.normSq (c i)) / 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => div_nonneg (radialSqrt_nonneg _) zero_le_two
  have hA1 : 0 < A + 1 := by linarith
  have hq := div_pos hε hA1
  refine ⟨(ε / (A + 1)) ^ 2, sq_pos_of_pos hq, ?_⟩
  intro s t hs hst hgap
  have h := root_lt (sub_nonneg.mpr hst) hgap
  rw [radialSqrt_sq_abs, abs_of_pos hq] at h
  have hlt := (lt_div_iff₀ hA1).mp h
  apply lt_of_le_of_lt (centralMoment_increment ℓ c hs hst)
  change A * _ < _
  linarith [radialSqrt_nonneg (t - s)]

/-- Exact image and uniqueness for the central moment. The proof takes
the supremum of a sublevel and uses the modulus estimate on either side. -/
theorem existsUnique_centralMoment_iff [Nonempty ι] (ℓ : ι → ℝ) {c : ι → ℂ}
    (hc : ∀ i, c i ≠ 0) (D : ℝ) :
    (∃! t : ℝ, 0 ≤ t ∧ centralMoment ℓ c t = D) ↔ realSlack ℓ ≤ D := by
  have hmono := centralMoment_strictMono ℓ hc
  constructor
  · rintro ⟨t, ⟨ht, rfl⟩, _⟩
    rw [← centralMoment_zero ℓ c]
    exact hmono.monotoneOn (Set.mem_Ici.mpr le_rfl) ht ht
  intro hD
  let S : Set ℝ := {t | 0 ≤ t ∧ centralMoment ℓ c t ≤ D}
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hD⟩
  obtain ⟨b, hb, hDb⟩ := centralMoment_unbounded ℓ hc D
  have hub : BddAbove S := by
    refine ⟨b, ?_⟩
    intro t ht
    by_contra! hbt
    exact (hDb.trans (hmono hb ht.1 hbt)).not_ge ht.2
  obtain ⟨r, hr⟩ := Real.exists_isLUB ⟨_, h0⟩ hub
  have hr0 : 0 ≤ r := hr.1 h0
  have hrD : centralMoment ℓ c r = D := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨δ, hδ, he⟩ := centralMoment_modulus ℓ c (sub_pos.mpr h)
      obtain ⟨s, hs, hs', hsr⟩ := hr.exists_between (sub_lt_self r hδ)
      have hg := he s r hs.1 hsr (by linarith)
      linarith [hs.2]
    · by_contra! h
      obtain ⟨δ, hδ, he⟩ := centralMoment_modulus ℓ c (sub_pos.mpr h)
      have hg := he r (r + δ / 2) hr0 (by linarith) (by linarith)
      have hmem : r + δ / 2 ∈ S := ⟨by linarith, by linarith⟩
      linarith [hr.1 hmem]
  exact ⟨r, ⟨hr0, hrD⟩, fun _ ht => hmono.injOn ht.1 hr0 (ht.2.trans hrD.symm)⟩

/-- The simplex inequality is exactly the criterion for the remaining
squared radius on the central cut, including the opposite face. -/
theorem central_cut_iff [Nonempty ι] {κ : Type*} [Fintype κ] (ℓ : ι → ℝ)
    {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) (h d : ℝ) (k : κ → ℝ) :
    (∃! t : ℝ, 0 ≤ t ∧ centralMoment ℓ c t + h + ∑ j, k j = d) ↔
      h + ∑ j, k j ≤ d - realSlack ℓ := by
  have eqn (t : ℝ) : (centralMoment ℓ c t + h + ∑ j, k j = d) ↔
      centralMoment ℓ c t = d - h - ∑ j, k j := by constructor <;> intro <;> linarith
  simp only [eqn, existsUnique_centralMoment_iff ℓ hc]
  constructor <;> intro <;> linarith

private theorem scale_term_bound (c : ℂ) {l t : ℝ} (hl : l ≠ 0) (ht : 0 ≤ t) :
    let a := Complex.normSq c / (radialSqrt (l ^ 2 + Complex.normSq c * t) + |l|)
    let b := Complex.normSq c / (2 * |l|)
    0 ≤ b - a ∧ b - a ≤ b ^ 2 / (2 * |l|) * t := by
  let y := radialSqrt (l ^ 2 + Complex.normSq c * t)
  let a := Complex.normSq c / (y + |l|)
  let b := Complex.normSq c / (2 * |l|)
  have hd : 0 < y + |l| :=
    add_pos_of_nonneg_of_pos (radialSqrt_nonneg _) (abs_pos.mpr hl)
  have hd0 : 0 < 2 * |l| := mul_pos zero_lt_two (abs_pos.mpr hl)
  have ha : 0 ≤ a := div_nonneg (Complex.normSq_nonneg _) hd.le
  have ha1 : a * (y + |l|) = Complex.normSq c := div_mul_cancel₀ _ hd.ne'
  have hb1 : b * (2 * |l|) = Complex.normSq c := div_mul_cancel₀ _ hd0.ne'
  have ha2 : a * t = y - |l| := by
    have hr := rationalise c hl ht
    rw [pairMoment, pairMoment, mul_zero, add_zero, radialSqrt_sq_abs] at hr
    dsimp [a, y]
    linarith only [hr]
  have he : b - a = a ^ 2 / (2 * |l|) * t := by
    rw [← mul_div_right_comm, eq_div_iff hd0.ne']
    linear_combination hb1 - ha1 - a * ha2
  have hba : 0 ≤ b - a := he.symm ▸ mul_nonneg (div_nonneg (sq_nonneg a) hd0.le) ht
  have hab := sub_nonneg.mp hba
  refine ⟨hba, he.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ((sq_le_sq₀ ha (ha.trans hab)).mpr hab) hd0.le) ht

/-- A linear error bound proves that rationalisation gives the right limit,
not just a positive value assigned separately at the origin. -/
theorem radialScaleSq_bound {ℓ : ι → ℝ} (c : ι → ℂ) (hl : ∀ i, ℓ i ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    |radialScaleSq ℓ c 0 - radialScaleSq ℓ c t| ≤
      (∑ i, (Complex.normSq (c i) / (2 * |ℓ i|)) ^ 2 / (2 * |ℓ i|)) * t := by
  rw [radialScaleSq_zero, radialScaleSq, ← Finset.sum_sub_distrib, Finset.sum_mul]
  rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => (scale_term_bound (c i) (hl i) ht).1))]
  exact Finset.sum_le_sum fun i _ => (scale_term_bound (c i) (hl i) ht).2

/-- The radial map on the actual complex q-plane. -/
def radialMap (ℓ : ι → ℝ) (c : ι → ℂ) (q : ℂ) : ℂ :=
  q * (radialSqrt (radialScaleSq ℓ c (Complex.normSq q)) : ℂ)

@[simp] theorem radialMap_zero (ℓ : ι → ℝ) (c : ι → ℂ) : radialMap ℓ c 0 = 0 := by
  simp [radialMap]

theorem radialMap_equivariant (ℓ : ι → ℝ) (c : ι → ℂ) {γ : ℂ}
    (hγ : Complex.normSq γ = 1) (q : ℂ) : radialMap ℓ c (γ * q) = γ * radialMap ℓ c q := by
  rw [radialMap, Complex.normSq_mul, hγ, one_mul, mul_assoc, radialMap]

variable [Nonempty ι] {ℓ : ι → ℝ} {c : ι → ℂ}

private theorem scale_ne_zero (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0) (t : ℝ) :
    (radialSqrt (radialScaleSq ℓ c t) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  intro h
  have hp := radialScaleSq_pos hl hc t
  have hsq := radialSqrt_sq hp.le
  rw [h, zero_pow two_ne_zero] at hsq
  exact hp.ne hsq

/-- The rescaled q-coordinate has standard moment equal to the full increase
in the sum of the w-moments. -/
theorem radialMap_moment (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0) (q : ℂ) :
    coordMoment (radialMap ℓ c q) = discArea ℓ c (Complex.normSq q) := by
  rw [coordMoment, radialMap, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
    radialSqrt_sq (radialScaleSq_pos hl hc _).le, mul_comm,
    radialScaleSq_mul c hl (Complex.normSq_nonneg q)]
  ring

/-- Existence of the inverse uses the whole image theorem. Equal target
moments determine equal squared radii, hence the same nonzero multiplier. -/
theorem radialMap_bijective (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0) :
    Function.Bijective (radialMap ℓ c) := by
  constructor
  · intro q r h
    have hh := congrArg coordMoment h
    rw [radialMap_moment hl hc, radialMap_moment hl hc] at hh
    have hr := (discArea_strictMono ℓ hc).injOn (Complex.normSq_nonneg q)
      (Complex.normSq_nonneg r) hh
    rw [radialMap, radialMap, hr] at h
    exact mul_right_cancel₀ (scale_ne_zero hl hc _) h
  · intro z
    obtain ⟨t, ⟨ht, hD⟩, _⟩ := (existsUnique_centralMoment_iff ℓ hc
      (realSlack ℓ + coordMoment z)).mpr (le_add_of_nonneg_right (coordMoment_nonneg z))
    let a : ℂ := radialSqrt (radialScaleSq ℓ c t)
    have ha : Complex.normSq a = radialScaleSq ℓ c t := by
      dsimp [a]
      rw [Complex.normSq_ofReal, ← sq, radialSqrt_sq (radialScaleSq_pos hl hc _).le]
    have hr : Complex.normSq (z / a) = t := by
      rw [Complex.normSq_div, ha, div_eq_iff (radialScaleSq_pos hl hc _).ne', mul_comm,
        radialScaleSq_mul c hl ht, discArea, hD, coordMoment]
      ring
    refine ⟨z / a, ?_⟩
    rw [radialMap, hr]
    exact div_mul_cancel₀ _ (scale_ne_zero hl hc t)

/-- On any central cut level at a regular residual value, this is the
ordinary diagonal moment equation after rescaling the first coordinate. -/
theorem radialMap_diagonal_cut {κ : Type*} [Fintype κ] {z w : ι → ℂ}
    {q y : ℂ} {U : κ → ℂ} {d : ℝ}
    (hr : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0)
    (hm : ∀ i, coordMoment (z i) - coordMoment (w i) = ℓ i)
    (hp : ∀ i, z i * w i = c i * q)
    (hcut : (∑ i, coordMoment (w i)) + coordMoment y + (∑ j, coordMoment (U j)) = d) :
    coordMoment (radialMap ℓ c q) + coordMoment y + (∑ j, coordMoment (U j)) =
      d - realSlack ℓ := by
  rw [radialMap_moment hr.2 hc, discArea, centralMoment_eq hm hp]
  linarith

end Cutting.Degeneration

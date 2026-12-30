module

public import Cutting.Degeneration.ActiveDual

/-!
# Clearing poles with a nonvanishing section

A single monomial with full support clears the negative exponents
of every normalised coordinate. The degree is unchanged, since the
correction uses only ordinary coordinates. This yields actual ratios
of sections even along coordinate divisors.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration

variable {I J : Type} [Fintype I] [Fintype J]
variable {W : J → Option I → ℤ}

variable {p : Option I → ℂ} {B : J → I → ℤ}

def monoValue (v : Option I → ℕ) (q : Option I → ℂ) : ℂ := ∏ l, q l ^ v l

omit [Fintype J] in
theorem mono_active {v : Option I → ℕ} {q : Option I → ℂ} (hq : monoValue v q ≠ 0)
    (l : Option I) (hl : 0 < v l) : q l ≠ 0 := by
  intro h
  exact (Finset.prod_ne_zero_iff.mp hq l (Finset.mem_univ _)) (by rw [h,zero_pow hl.ne'])

omit [Fintype J] in
private theorem mono_shift (q : Option I → ℂ) (m v : Option I → ℕ)
    (a : Option I → ℤ) (h : ∀ l, (m l : ℤ) = (v l : ℤ) + a l)
    (hs : ∀ l, q l = 0 → a l = 0) :
    monoValue m q = monoValue v q * ∏ l, avoidZero (q l) ^ a l := by
  unfold monoValue
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : q l = 0
  · have he := h l
    rw [hs l hl,add_zero] at he
    rw [hs l hl,zpow_zero,mul_one,show m l = v l by omega]
  rw [show avoidZero (q l) = q l by simp [avoidZero,hl],← zpow_natCast (q l) (m l),h l,
    zpow_add₀ hl,zpow_natCast]

theorem ActiveDual.ratio (h : ActiveDual W p B) {v : Option I → ℕ} (hv : Neutral W v)
    (hs : ∀ l, 0 < v l ↔ p l ≠ 0) (i : I) :
    ∃ u w : Option I → ℕ, Neutral W u ∧ Neutral W w ∧ u none = w none ∧
      monoValue w p ≠ 0 ∧ ∃ c : ℂ, ∀ q, monoValue w q ≠ 0 →
        adjust W B p q (some i) = c * (monoValue u q / monoValue w q) := by
  classical
  let a := offset W B (some i)
  let N := 1 + ∑ l, (a l).natAbs
  let w := fun l => N * v l
  let m := fun l => ((w l : ℤ) + a l).toNat
  let u := fun l => m l + if l = some i then 1 else 0
  have hwpos (l) : 0 < w l ↔ p l ≠ 0 := by
    have hn : 0 < N := Nat.add_pos_left Nat.one_pos _
    rw [← hs l]
    exact ⟨fun h => Nat.pos_of_ne_zero fun he => h.ne' (by simp [w,he]),Nat.mul_pos hn⟩
  have hw : Neutral W w := by
    intro k
    simp only [w,Nat.cast_mul]
    simp_rw [mul_left_comm (W k _) (N : ℤ)]
    rw [← Finset.mul_sum,hv k,mul_zero]
  have hm (l) : (m l : ℤ) = (w l : ℤ) + a l := by
    apply Int.toNat_of_nonneg
    by_cases hp : p l = 0
    · rw [show a l = 0 from h.support _ l hp,add_zero]
      positivity
    have hle : (a l).natAbs ≤ N :=
      le_trans (Finset.single_le_sum (f := fun j => (a j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)) (Nat.le_add_left _ 1)
    have hw' : N ≤ w l := Nat.le_mul_of_pos_right _ ((hs l).mpr hp)
    omega
  have hu : Neutral W u := by
    intro k
    simp only [u,Nat.cast_add,hm,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,
      mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,hw k,zero_add]
    rw [show ∑ l, W k l * a l = -W k (some i) from h.weight k i,neg_add_cancel]
  have hd : u none = w none := by
    have hh := hm none
    rw [show a none = 0 from offset_tag W B _,add_zero] at hh
    simp [u,show m none = w none by omega]
  refine ⟨u,w,hu,hw,hd,support_monomial_ne_zero (fun l => (hwpos l).mp),
    (∏ l, avoidZero (p l) ^ a l)⁻¹,?_⟩
  intro q hq
  have hq' (l) (he : q l = 0) : a l = 0 := by
    apply h.support
    by_contra hn
    exact mono_active hq l ((hwpos l).mpr hn) he
  have he : monoValue u q = monoValue m q * q (some i) := by
    simp only [monoValue,u,pow_add,pow_boole,Finset.prod_mul_distrib,Finset.prod_ite_eq',
      Finset.mem_univ,ite_true]
  rw [he,mono_shift q m w a hm hq']
  change q (some i) * (∏ l, (avoidZero (q l) / avoidZero (p l)) ^ a l) = _
  simp only [div_zpow,Finset.prod_div_distrib]
  rw [mul_assoc (monoValue w q),mul_div_cancel_left₀ _ hq,div_eq_mul_inv]
  ring
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}

def SmoothRatios (W : J → Option I → ℤ) (f : V → Option I → ℂ) (x : V) : Prop :=
  ∀ u w : Option I → ℕ, Neutral W u → Neutral W w → u none = w none →
    monoValue w (f x) ≠ 0 →
    (∀ᶠ y in 𝓝 x, monoValue w (f y) ≠ 0) ∧
    ContDiffAt ℝ ∞ (fun y => monoValue u (f y) / monoValue w (f y)) x

theorem SmoothRatios.adjusted {f : V → Option I → ℂ} (hs : SmoothRatios W f x)
    (ha : ActiveDual W (f x) B) (hb : Balanced W (f x)) (hx : f x none ≠ 0) (i : I) :
    ContDiffAt ℝ ∞ (fun y => adjust W B (f x) (f y) (some i)) x := by
  obtain ⟨v,hv,hsupp⟩ := balanced_support hx hb
  obtain ⟨u,w,hu,hw,hd,hn,c,hc⟩ := ha.ratio hv hsupp i
  obtain ⟨he,hr⟩ := hs u w hu hw hd hn
  exact (contDiffAt_const (c := c) |>.mul hr).congr_of_eventuallyEq
    (he.mono fun y hy => hc _ hy)

end Cutting.Degeneration

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Tactic.Choose

/-!
# Divisibility in high degree (Part II, Theorem 5.6(i))

Each positive-degree monomial may require a different power to clear
denominators. Dickson's lemma gives a uniform degree bound beyond which
every monomial is divisible by one of the prescribed powers.
-/

@[expose] public section

namespace Cutting.Hypertoric

variable {σ : Type*} [Fintype σ]

/-- In a monotone sequence of exponent vectors, take a step after all bounded
coordinates have stabilised. Every multiple of this step fits into some term. -/
private theorem exists_step (x : ℕ → σ → ℕ) (hx : Monotone x) :
    ∃ k, ∀ m : ℕ, ∃ t, m • (x (k + 1) - x k) ≤ x t := by
  have hcoord (i : σ) : ∃ j, ∀ k ≥ j, ∀ m : ℕ, ∃ t, m * (x (k + 1) i - x k i) ≤ x t i := by
    by_cases hb : BddAbove (Set.range fun n => x n i)
    · obtain ⟨j, hj⟩ := Nat.sSup_mem (Set.range_nonempty _) hb
      refine ⟨j, ?_⟩
      intro k hk m
      have hle : x (k + 1) i ≤ x k i :=
        (le_csSup hb (Set.mem_range_self (k + 1))).trans (hj ▸ hx hk i)
      exact ⟨k, by rw [Nat.sub_eq_zero_of_le hle, mul_zero]; exact Nat.zero_le _⟩
    · refine ⟨0, ?_⟩
      intro k _ m
      by_contra h
      apply hb
      refine ⟨m * (x (k + 1) i - x k i), ?_⟩
      rintro _ ⟨t, rfl⟩
      exact le_of_not_ge fun ht => h ⟨t, ht⟩
  choose j hj using hcoord
  let k := Finset.univ.sup j
  refine ⟨k, ?_⟩
  intro m
  choose l hl using fun i => hj i k (Finset.le_sup (Finset.mem_univ i)) m
  refine ⟨Finset.univ.sup l, ?_⟩
  intro i
  rw [Pi.smul_apply, smul_eq_mul]
  exact (hl i).trans (hx (Finset.le_sup (Finset.mem_univ i)) i)

/-- For a grading closed under subtraction of comparable monomials, all
sufficiently high degrees are covered by the chosen powers of positive-degree
monomials. The exponent `N b` can depend on the divisor `b`. -/
theorem exists_high_degree_bound (grade : ℕ → (σ → ℕ) → Prop)
    (hsub : ∀ {m n : ℕ} {a b : σ → ℕ}, grade m a → grade n b → m < n → a ≤ b →
      grade (n - m) (b - a)) (N : (σ → ℕ) → ℕ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ∀ a, grade n a →
      ∃ r : ℕ, 0 < r ∧ ∃ b, grade r b ∧ N b • b ≤ a := by
  by_contra h
  have hu : ∀ M : ℕ, ∃ n > M, ∃ a, grade n a ∧
      ¬ ∃ r : ℕ, 0 < r ∧ ∃ b, grade r b ∧ N b • b ≤ a := by
    intro M
    by_contra hM
    apply h
    refine ⟨M + 1, ?_⟩
    intro n hn a ha
    by_contra hbad
    exact hM ⟨n, hn, a, ha, hbad⟩
  obtain ⟨n, hn, hbad⟩ := Nat.exists_strictMono_subsequence hu
  choose a ha using hbad
  obtain ⟨g, hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq a
  obtain ⟨k, hk⟩ := exists_step (a ∘ g) (fun _ _ => hg _ _)
  have hlt := hn (g.strictMono (Nat.lt_succ_self k))
  obtain ⟨t, ht⟩ := hk (N (a (g (k + 1)) - a (g k)))
  exact (ha (g t)).2 ⟨_, Nat.sub_pos_of_lt hlt, _,
    hsub (ha _).1 (ha _).1 hlt (hg _ _ (Nat.le_succ k)), ht⟩

/-- Suppose multiplication by `a / B` preserves the ring in high degrees and
raises the degree by one. Starting with a sufficiently high power of `B`,
we can iterate indefinitely, clearing every power of the fraction at once. -/
theorem powers_dvd_of_high_degree {A : Type*} [CommRing A] (grade : ℕ → A → Prop)
    (h1 : grade 0 1)
    (hmul : ∀ {m n : ℕ} {a b : A}, grade m a → grade n b → grade (m + n) (a * b))
    {r : ℕ} (hr : 0 < r) {B a : A} (hb : grade r B) (ha : grade (r + 1) a)
    (hcancel : ∀ {n : ℕ} {p : A}, grade (r + n) (B * p) → grade n p)
    (hh : ∃ H : ℕ, ∀ n : ℕ, H ≤ n → ∀ p, grade n p → B ∣ p * a) :
    ∃ M : ℕ, ∀ k : ℕ, B ^ k ∣ B ^ M * a ^ k := by
  obtain ⟨M, hM⟩ := hh
  have hpow (m : ℕ) : grade (m * r) (B ^ m) := by
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      rw [Nat.succ_mul, pow_succ]
      exact hmul ih hb
  have hiter (k : ℕ) : ∃ c, grade (M * r + k) c ∧ B ^ M * a ^ k = B ^ k * c := by
    induction k with
    | zero => exact ⟨B ^ M, hpow M, by simp⟩
    | succ k ih =>
      obtain ⟨c, hc, he⟩ := ih
      have hle : M ≤ M * r + k := (Nat.le_mul_of_pos_right M hr).trans (Nat.le_add_right _ _)
      obtain ⟨d, hd⟩ := hM _ hle c hc
      refine ⟨d, hcancel ?_, ?_⟩
      · rw [← hd, show r + (M * r + (k + 1)) = M * r + k + (r + 1) by omega]
        exact hmul hc ha
      · rw [pow_succ, pow_succ, ← mul_assoc, he, mul_assoc, hd, mul_assoc]
  exact ⟨M, fun k => (hiter k).imp fun _ hc => hc.2⟩

end Cutting.Hypertoric

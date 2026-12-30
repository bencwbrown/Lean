module

public import Cutting.Exponents
public import Cutting.Hypertoric.RealSlack
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Cast

/-!
# The minimum cut degree (Part II, §6.1)

Fix a residual weight x. The input `ℓ i` is the integer ⟨x, uᵢ⟩ + λᵢ.
We work in the polynomial ring before imposing the moment-map equations,
representing the monomial zᵃwᵇyᶜ by its exponents.
-/

@[expose] public section

namespace Cutting.Hypertoric

variable {ι : Type*}

/-- The exponent equations (36). Subtraction takes place in the integers. -/
def HasWeight (ℓ : ι → ℤ) (a b : ι → ℕ) : Prop :=
  ∀ i, (a i : ℤ) - b i = ℓ i

/-- In (38) the extra powers of the products zᵢwᵢ are uniquely determined. -/
theorem normal_form {ℓ : ι → ℤ} {a b : ι → ℕ} (h : HasWeight ℓ a b) :
    ∃! s : ι → ℕ, ∀ i, a i = (ℓ i).toNat + s i ∧ b i = (-ℓ i).toNat + s i := by
  refine ⟨fun i => min (a i) (b i), fun i => split_exponents (h i), ?_⟩
  intro s hs
  funext i
  exact (unique_extra (h i)).unique (hs i) (split_exponents (h i))

variable [Fintype ι]

def slack (ℓ : ι → ℤ) : ℕ := ∑ i, (-ℓ i).toNat

/-- The integer formula agrees with the real slack function of Part I. -/
theorem cast_slack (ℓ : ι → ℤ) :
    (slack ℓ : ℝ) = realSlack (fun i => (ℓ i : ℝ)) := by
  rw [slack, Nat.cast_sum, realSlack]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ((-ℓ i).toNat : ℤ) = max 0 (-ℓ i) := by omega
  rw [← Int.cast_natCast, hi, Int.cast_max, Int.cast_zero, Int.cast_neg]

/-- The variables wᵢ and y have cut weight one. Each zᵢ has weight zero. -/
def cutDegree (b : ι → ℕ) (c : ℕ) : ℕ := (∑ i, b i) + c

theorem cutDegree_eq {ℓ : ι → ℤ} {a b : ι → ℕ} (h : HasWeight ℓ a b) (c : ℕ) :
    cutDegree b c = slack ℓ + (∑ i, min (a i) (b i)) + c := by
  unfold cutDegree slack
  rw [← Finset.sum_add_distrib]
  exact congrArg (· + c) (Finset.sum_congr rfl fun i _ => (split_exponents (h i)).2)

/-- A monomial of exact degree d exists iff the slack is at most d.
The reverse direction uses the minimal monomial (37) and a power of y. -/
theorem exists_cutDegree_iff (ℓ : ι → ℤ) (d : ℕ) :
    (∃ (a b : ι → ℕ) (c : ℕ), HasWeight ℓ a b ∧ cutDegree b c = d) ↔ slack ℓ ≤ d := by
  constructor
  · rintro ⟨a, b, c, h, rfl⟩
    rw [cutDegree_eq h]
    omega
  · intro hd
    refine ⟨fun i => (ℓ i).toNat, fun i => (-ℓ i).toNat, d - slack ℓ, ?_, ?_⟩
    · intro i
      dsimp
      omega
    · exact Nat.add_sub_of_le hd

end Cutting.Hypertoric

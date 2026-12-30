module

public import Cutting.Hypertoric.RegularFunctions

/-!
# Comparing denominators on two charts
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open PrimeSpectrum TopologicalSpace

namespace Regular

variable {R : Type*} [CommRing R] [IsDomain R] {U : Opens (PrimeSpectrum R)}

/-- Start with a strictly positive power, even for an already polynomial section. -/
theorem clear_pos {r : R} (hr : r ≠ 0) (h : basicOpen r ≤ U) (s : Regular U) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : R, algebraMap R (Regular U) (r ^ k) * s = algebraMap R _ a := by
  obtain ⟨k, a, ha⟩ := clear hr h s
  refine ⟨k+1, Nat.succ_pos _, r*a, ?_⟩
  rw [pow_succ', map_mul, mul_assoc, ha, map_mul]

/-- Changing charts gives divisibility in the original ring. -/
theorem dvd_on_chart {v b a : R} (hv : basicOpen v ≤ U) {s : Regular U}
    (ha : algebraMap R (Regular U) b * s = algebraMap R _ a) :
    ∃ N : ℕ, b ∣ v ^ N * a := by
  by_cases h0 : v = 0
  · exact ⟨1, by simp [h0]⟩
  obtain ⟨N, c, hc⟩ := clear h0 hv s
  refine ⟨N, c, injective h0 hv ?_⟩
  rw [map_mul, map_mul, ← ha, ← hc, mul_left_comm]

end Regular

end Cutting.Hypertoric

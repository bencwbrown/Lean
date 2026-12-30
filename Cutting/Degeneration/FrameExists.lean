module

public import Cutting.Degeneration.CutFrame

/-!
# The algebraic frame attached to an axial map

Divide each row by the value of the axial vector in that row.
The resulting matrix matches the normalisation used in the
algebraic family. An inverse on the image decodes the slots.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι : Type} {n : ℕ}

def axisMatrix (L : Axis (Fin n) →L[ℂ] (ι → ℂ)) (i : ι) (j : Fin n) : ℂ :=
  L (0, Pi.single j 1) i / L (1, 0) i

variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)}

theorem axisMatrix_form (hc : ∀ i, L (1, 0) i ≠ 0) (b : Axis (Fin n)) (i : ι) :
    L b i = L (1, 0) i * (b.1 + ∑ j, axisMatrix L i j * b.2 j) := by
  have hb : b = b.1 • (1, 0) + ∑ j, b.2 j • ((0, Pi.single j 1) : Axis (Fin n)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext k
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hb]
  rw [map_add, map_smul, map_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, mul_add, Finset.mul_sum, mul_comm b.1]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, axisMatrix, ← mul_assoc,
    mul_div_cancel₀ _ (hc i), mul_comm]

theorem frame_exists [Fintype ι] (hL : Function.Injective L) (hc : ∀ i, L (1, 0) i ≠ 0) :
    ∃ R, CutFrame L (axisMatrix L) (L (1, 0)) R := by
  obtain ⟨R, hR⟩ := decoder_exists hL
  exact ⟨R, hc, axisMatrix_form hc, hR⟩

end Cutting.Degeneration.Transport

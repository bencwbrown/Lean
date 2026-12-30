module

public import Cutting.Degeneration.RadialDensity
public import Cutting.Degeneration.RadialJacobian
import Mathlib.Tactic.Linarith

/-!
# A smooth representative on each regular pair level

The sign of l chooses the entry whose modulus stays positive, even at
q = 0. Fix its phase to be positive real. The product then determines
the other entry smoothly. This representative meets each orbit once.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration

/-- The larger modulus at the chosen level. -/
def sectionRadius (l : ℝ) (c q : ℂ) : ℝ :=
  Real.sqrt (Real.sqrt (l ^ 2 + Complex.normSq c * Complex.normSq q) + |l|)

def sectionZ (l : ℝ) (c q : ℂ) : ℂ :=
  if 0 < l then (sectionRadius l c q : ℂ) else c * q / sectionRadius l c q

def sectionW (l : ℝ) (c q : ℂ) : ℂ :=
  if 0 < l then c * q / sectionRadius l c q else (sectionRadius l c q : ℂ)

variable {l : ℝ}

theorem sectionRadius_pos (hl : l ≠ 0) (c q : ℂ) :
    0 < sectionRadius l c q :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (abs_pos.mpr hl))

theorem sectionRadius_contDiff (hl : l ≠ 0) (c : ℂ) :
    ContDiff ℝ ∞ (sectionRadius l c) := by
  have h : ContDiff ℝ ∞ (fun q : ℂ => l ^ 2 + Complex.normSq c * Complex.normSq q) :=
    contDiff_const.add (contDiff_const.mul normSq_contDiff)
  have hr := h.sqrt fun q => (radialArgument_pos hl c (Complex.normSq_nonneg q)).ne'
  exact (hr.add contDiff_const).sqrt fun _ =>
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (abs_pos.mpr hl)).ne'

private theorem partner_contDiff (hl : l ≠ 0) (c : ℂ) :
    ContDiff ℝ ∞ (fun q : ℂ => c * q / (sectionRadius l c q : ℂ)) := by
  have hr := (sectionRadius_contDiff hl c).inv fun q => (sectionRadius_pos hl c q).ne'
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
  exact (contDiff_const.mul contDiff_id).mul (Complex.ofRealCLM.contDiff.comp hr)

theorem sectionZ_contDiff (hl : l ≠ 0) (c : ℂ) :
    ContDiff ℝ ∞ (sectionZ l c) := by
  unfold sectionZ
  by_cases h : 0 < l
  · simp only [ite_eq_left h]
    exact Complex.ofRealCLM.contDiff.comp (sectionRadius_contDiff hl c)
  · simp only [ite_eq_right h]
    exact partner_contDiff hl c

theorem sectionW_contDiff (hl : l ≠ 0) (c : ℂ) :
    ContDiff ℝ ∞ (sectionW l c) := by
  unfold sectionW
  by_cases h : 0 < l
  · simp only [ite_eq_left h]
    exact partner_contDiff hl c
  · simp only [ite_eq_right h]
    exact Complex.ofRealCLM.contDiff.comp (sectionRadius_contDiff hl c)

theorem section_product (hl : l ≠ 0) (c q : ℂ) :
    sectionZ l c q * sectionW l c q = c * q := by
  have h := Complex.ofReal_ne_zero.mpr (sectionRadius_pos hl c q).ne'
  unfold sectionZ sectionW
  split
  · exact mul_div_cancel₀ _ h
  · exact div_mul_cancel₀ _ h

private theorem dominant_difference (hl : l ≠ 0) (c q : ℂ) :
    coordMoment (sectionRadius l c q : ℂ) -
      coordMoment (c * q / (sectionRadius l c q : ℂ)) = |l| := by
  let r := Real.sqrt (l ^ 2 + Complex.normSq c * Complex.normSq q)
  have hr : r ^ 2 = l ^ 2 + Complex.normSq c * Complex.normSq q :=
    Real.sq_sqrt (radialArgument_pos hl c (Complex.normSq_nonneg q)).le
  have hp : 0 < r + |l| := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (abs_pos.mpr hl)
  have he : Complex.normSq c * Complex.normSq q / (r + |l|) = r - |l| := by
    rw [div_eq_iff hp.ne']
    nlinarith only [hr, sq_abs l]
  rw [coordMoment, coordMoment, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_ofReal, ← sq, sectionRadius, Real.sq_sqrt hp.le]
  change (r + |l|) / 2 - Complex.normSq c * Complex.normSq q / (r + |l|) / 2 = |l|
  rw [he]
  ring

theorem section_moment (hl : l ≠ 0) (c q : ℂ) :
    coordMoment (sectionZ l c q) - coordMoment (sectionW l c q) = l := by
  have hd := dominant_difference hl c q
  unfold sectionZ sectionW
  split
  · rename_i h
    exact hd.trans (abs_of_pos h)
  · rename_i h
    rw [abs_of_nonpos (le_of_not_gt h)] at hd
    linarith

private theorem phase_of_first {z w Z W : ℂ} (hZ : Z ≠ 0)
    (he : Complex.normSq z = Complex.normSq Z) (hp : z * w = Z * W) :
    ∃! γ : ℂ, Complex.normSq γ = 1 ∧ z = γ * Z ∧ w = γ⁻¹ * W := by
  have hu : Complex.normSq (z / Z) = 1 := by
    rw [Complex.normSq_div, he, div_self (Complex.normSq_pos.mpr hZ).ne']
  have hγ : z / Z ≠ 0 := Complex.normSq_pos.mp (by rw [hu]; exact zero_lt_one)
  refine ⟨z / Z, ⟨hu, (div_mul_cancel₀ _ hZ).symm, ?_⟩, ?_⟩
  · apply mul_left_cancel₀ hγ
    rw [mul_inv_cancel_left₀ hγ]
    apply mul_left_cancel₀ hZ
    rw [← mul_assoc, mul_div_cancel₀ _ hZ, hp]
  · intro γ h
    exact (eq_div_iff hZ).mpr h.2.1.symm

/-- The whole level is obtained from the section by a unique phase.
The nonzero coordinate may be different for different pairs. -/
theorem section_orbit (hl : l ≠ 0) {c q z w : ℂ}
    (hm : coordMoment z - coordMoment w = l) (hp : z * w = c * q) :
    ∃! γ : ℂ, Complex.normSq γ = 1 ∧
      z = γ * sectionZ l c q ∧ w = γ⁻¹ * sectionW l c q := by
  have hp' := section_product hl c q
  have hm' := section_moment hl c q
  have moment (a b : ℂ) (h : coordMoment a - coordMoment b = l) (h' : a * b = c * q) :
      pairMoment l c (Complex.normSq q) = coordMoment b := by
    refine pairMoment_eq (coordMoment_nonneg _) (coordMoment_nonneg _) h ?_
    rw [← Complex.normSq_mul, ← h', Complex.normSq_mul, coordMoment, coordMoment]
    ring
  have hw := (moment z w hm hp).symm.trans (moment _ _ hm' hp')
  unfold coordMoment at hm hm' hw
  rcases regular_pair_chart (section_moment hl c q) hp' hl with h | h
  · exact phase_of_first h.2.2.1 (by linarith) (hp.trans hp'.symm)
  · obtain ⟨δ, ⟨hδ, hW, hZ⟩, huniq⟩ := phase_of_first (z := w) (w := z)
      (W := sectionZ l c q) h.2.2.1 (by linarith)
      (by rw [mul_comm w, hp, mul_comm (sectionW l c q), hp'])
    refine ⟨δ⁻¹, ⟨by rw [Complex.normSq_inv, hδ, inv_one], hZ, by rw [inv_inv]; exact hW⟩, ?_⟩
    rintro γ ⟨hγ, hz, hw'⟩
    apply inv_injective
    rw [inv_inv]
    exact huniq _ ⟨by rw [Complex.normSq_inv, hγ, inv_one], hw', by rw [inv_inv]; exact hz⟩

end Cutting.Degeneration

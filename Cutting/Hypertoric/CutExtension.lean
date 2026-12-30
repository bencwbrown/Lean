module

public import Cutting.Hypertoric.CutSections
public import Cutting.Hypertoric.ChartDenominators
public import Cutting.Hypertoric.CutDivision

/-!
# Extension from the cutting-semistable open

Clear the denominator of a section of joint degree one on a nonempty
monomial chart. The numerator has degree one more than the denominator.
Regularity on the other charts supplies the divisibilities needed by
`cutMono_dvd_of_charts`. Cancelling gives a polynomial of joint degree one.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial PrimeSpectrum

variable {ι K Y ρ : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d : ℕ)

local notation "J" => momentIdeal g
local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)
local notation "U" => semistableOpen (momentIdeal g) iota lam
local notation "T" => Regular (cylinder (semistableOpen (momentIdeal g) iota lam))
local notation "S" => CutRegular (momentIdeal g) iota lam d
local notation "W" => jointSpace (momentIdeal g) iota lam d
local notation "res" => cutRestrict (momentIdeal g) iota lam d
local notation "toProd" => productPolynomial (momentIdeal g) iota lam
local notation "toCut" => cutPolynomial (momentIdeal g) iota lam d

local notation "V" => cutOpen (momentIdeal g) iota lam d

variable [CharZero K] [(extendedIdeal (momentIdeal g)).IsPrime]

private theorem joint_cancel (hsep : SeparatesWeights K Y)
    {r n : ℕ} {b a : (Q)[X]} (hb : b ∈ W r) (hb0 : b ≠ 0) (ha : b*a ∈ W (r+n)) :
    a ∈ W n := by
  rw [mem_jointSpace_iff g iota lam d _ hsep] at hb ha ⊢
  exact hb.cancel hb0 ha

omit [(extendedIdeal (momentIdeal g)).IsPrime] in
private theorem joint_mul (hsep : SeparatesWeights K Y)
    {m n : ℕ} {a b : (Q)[X]} (ha : a ∈ W m) (hb : b ∈ W n) : a*b ∈ W (m+n) := by
  rw [mem_jointSpace_iff g iota lam d _ hsep] at ha hb ⊢
  exact ha.mul hb

variable [Fintype ρ] {g} {n : ℕ} (hg : LinearIndependent K g)
  (hdim : Fintype.card ι = Fintype.card ρ + n)

include hg hdim in
private theorem extend_on_chart (hsep : SeparatesWeights K Y)
    {s : S} (hs : s ∈ cutSections g iota lam d 1) {m : ℕ} {v : CutExponent ι}
    (hm : 0 < m) (hv : CutGrade iota lam d m v) (hv0 : cutMono J v ≠ 0) :
    ∃ p ∈ W 1, toCut p = s := by
  have hV := cutChart_le J iota lam d hm hv
  have hinj : Function.Injective (toCut) := Regular.injective hv0 hV
  obtain ⟨k, hk, a, ha⟩ := Regular.clear_pos hv0 hV s
  let b := k • v
  have hb : CutGrade iota lam d (k*m) b := hv.smul k
  have he : cutMono J b = cutMono J v ^ k := cutMono_smul J k v
  have hb0 : cutMono J b ≠ 0 := he.symm ▸ pow_ne_zero k hv0
  have hbW : cutMono J b ∈ W (k*m) := Submodule.subset_span ⟨b, hb, rfl⟩
  have hba : toCut (cutMono J b) * s = toCut a := by rw [he]; exact ha
  have haW : a ∈ W (k*m+1) := by
    apply (mem_cutSections_polynomial g iota lam d hsep hinj _ a).mp
    rw [← hba]
    have hB := (mem_cutSections_polynomial g iota lam d hsep hinj _ _).mpr hbW
    rw [mem_cutSections] at hB hs ⊢
    exact hB.mul hs
  have hdvd : cutMono J b ∣ a := by
    refine cutMono_dvd_of_charts hg hdim iota lam d (Nat.mul_pos hk hm) hb hb0 haW ?_
      (joint_mul g iota lam d hsep) (joint_cancel g iota lam d hsep hbW hb0)
    intro l hl e he'
    exact Regular.dvd_on_chart (cutChart_le J iota lam d hl he') (s := s)
      (b := cutMono J b) (a := a) hba
  obtain ⟨p, hp⟩ := hdvd
  refine ⟨p, joint_cancel g iota lam d hsep hbW hb0 (hp ▸ haW), ?_⟩
  apply Regular.cancel hv0 hV k
  have he' : toCut (cutMono J v ^ k) * toCut p = toCut (cutMono J v ^ k) * s := by
    rw [← he, ← map_mul, ← hp, hba]
  exact he'

include hg hdim in
/-- Every section on the cut comes from a joint semi-invariant polynomial.
An empty semistable locus is allowed. -/
theorem extend_cutSection (hsep : SeparatesWeights K Y) {s : S}
    (hs : s ∈ cutSections g iota lam d 1) : ∃ p ∈ W 1, toCut p = s := by
  by_cases hx : ∃ x, x ∈ V
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨m, hm, v, hv, h⟩ := (mem_cutOpen J iota lam d x).mp hx
    exact extend_on_chart iota lam d hg hdim hsep hs hm hv (fun h0 => h (h0 ▸ x.asIdeal.zero_mem))
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    apply Subtype.ext
    funext x
    exact (hx ⟨x.val, x.property⟩).elim

end Cutting.Hypertoric

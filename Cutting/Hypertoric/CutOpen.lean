module

public import Cutting.Hypertoric.CutMonomials
public import Cutting.Hypertoric.ProductSections

/-!
# The semistable open for the joint character

Every monomial of positive joint degree has a base factor of positive
tensor degree. Its nonvanishing therefore puts the base point in the
original semistable locus.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open PrimeSpectrum TopologicalSpace Polynomial

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d : ℕ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J

/-- Union of the monomial charts for positive multiples of (ν,d). -/
def cutOpen : Opens (PrimeSpectrum (Q)[X]) :=
  ⨆ e : {e // ∃ n : ℕ, 0 < n ∧ CutGrade iota lam d n e}, basicOpen (cutMono J e.val)

local notation "V" => cutOpen J iota lam d

theorem cutChart_le {n : ℕ} {e : CutExponent ι} (hn : 0 < n) (he : CutGrade iota lam d n e) :
    basicOpen (cutMono J e) ≤ V :=
  le_iSup (fun e : {e // ∃ n : ℕ, 0 < n ∧ CutGrade iota lam d n e} =>
    basicOpen (cutMono J e.val)) ⟨e, n, hn, he⟩

theorem mem_cutOpen (x : PrimeSpectrum (Q)[X]) :
    x ∈ V ↔ ∃ n : ℕ, 0 < n ∧ ∃ e, CutGrade iota lam d n e ∧ cutMono J e ∉ x.asIdeal := by
  constructor
  · intro hx
    obtain ⟨⟨e, n, hn, he⟩, h⟩ := Opens.mem_iSup.mp hx
    exact ⟨n, hn, e, he, h⟩
  · rintro ⟨n, hn, e, he, h⟩
    exact cutChart_le J iota lam d hn he h

/-- Using all joint semi-invariants gives the same open as the monomial charts. -/
theorem mem_cutOpen_iff_jointSpace (x : PrimeSpectrum (Q)[X]) :
    x ∈ V ↔ ∃ n : ℕ, 0 < n ∧ ∃ p ∈ jointSpace J iota lam d n, p ∉ x.asIdeal := by
  constructor
  · intro hx
    obtain ⟨n, hn, e, he, h⟩ := (mem_cutOpen J iota lam d x).mp hx
    exact ⟨n, hn, cutMono J e, Submodule.subset_span ⟨e, he, rfl⟩, h⟩
  · rintro ⟨n, hn, p, hp, h⟩
    by_contra hx
    apply h
    clear h
    unfold jointSpace at hp
    induction hp using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨e, he, rfl⟩ := hm
      by_contra he'
      exact hx (cutChart_le J iota lam d hn he he')
    | zero => exact x.asIdeal.zero_mem
    | add _ _ _ _ ha hb => exact x.asIdeal.add_mem ha hb
    | smul c _ _ ha => exact x.asIdeal.smul_of_tower_mem c ha

/-- Forgetting y carries the cut semistable locus into the original one. -/
theorem cutOpen_le : V ≤ cylinder (semistableOpen J iota lam) := by
  intro x hx
  obtain ⟨n, hn, e, he, h⟩ := (mem_cutOpen J iota lam d x).mp hx
  refine (mem_semistableOpen J iota lam (PrimeSpectrum.comap C x)).mpr
    ⟨n, hn, Ideal.Quotient.mk (extendedIdeal J) (MvPolynomial.monomial (baseExp e) 1), ?_, ?_⟩
  · rw [semiInvariant_eq_span]
    exact Submodule.subset_span ⟨baseExp e, he.1, rfl⟩
  · intro hmem
    apply h
    rw [cutMono, ← C_mul_X_pow_eq_monomial]
    exact x.asIdeal.mul_mem_right _ hmem

/-- Pullbacks scaling each monomial by a unit preserve the joint charts. -/
theorem preserves_cutOpen (f : (Q)[X] →+* (Q)[X])
    (hf : ∀ e, ∃ c : Kˣ, f (cutMono J e) = (c : K) • cutMono J e) :
    (V).carrier ⊆ PrimeSpectrum.comap f ⁻¹' (V).carrier := by
  intro x hx
  obtain ⟨n, hn, e, he, h⟩ := (mem_cutOpen J iota lam d x).mp hx
  change PrimeSpectrum.comap f x ∈ V
  apply cutChart_le J iota lam d hn he
  change f (cutMono J e) ∉ x.asIdeal
  obtain ⟨c, hc⟩ := hf e
  rw [hc]
  intro hmem
  have h' := x.asIdeal.smul_of_tower_mem ((c : K)⁻¹) hmem
  rw [inv_smul_smul₀ c.ne_zero] at h'
  exact h h'

end Cutting.Hypertoric

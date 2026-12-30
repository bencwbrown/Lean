module

public import Cutting.Hypertoric.ChartExtension
public import Cutting.Hypertoric.RegularFunctions

/-!
# The semistable locus and the character line

For the character linearisation we work on the presentation of the quotient.
A section is a regular function on the semistable open with the pullback law
of §2. This space is specified independently of restriction from the fibre.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open AlgebraicGeometry PrimeSpectrum TopologicalSpace MvPolynomial Multiplicative

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J

/-- The union of the positive monomial charts in the prime spectrum of P/JP. -/
def semistableOpen : Opens (PrimeSpectrum Q) :=
  ⨆ t : {t // PositiveChart iota lam t}, basicOpen (chartMonomial J t.val)

local notation "U" => semistableOpen J iota lam
local notation "S" => Regular (semistableOpen J iota lam)

theorem chart_le {t : ι → ℤ} (ht : PositiveChart iota lam t) :
    basicOpen (chartMonomial J t) ≤ U :=
  le_iSup (fun t : {t // PositiveChart iota lam t} => basicOpen (chartMonomial J t.val))
    ⟨t, ht⟩

/-- This is exactly the locus defined by nonvanishing of a positive-degree
semi-invariant, including when the candidate is a sum of many full weights. -/
theorem mem_semistableOpen (x : PrimeSpectrum Q) :
    x ∈ U ↔ ∃ (m : ℕ), 0 < m ∧ ∃ f ∈ semiInvariant J iota (m • iota lam), f ∉ x.asIdeal := by
  constructor
  · intro hx
    obtain ⟨⟨t, m, hm, ht⟩, h⟩ := Opens.mem_iSup.mp hx
    exact ⟨m, hm, chartMonomial J t, ht ▸ chartMonomial_mem J iota t, h⟩
  · rintro ⟨m, hm, a, ha, h⟩
    by_contra hx
    apply h
    obtain ⟨s, hs⟩ := exists_weight_sum J a
    rw [← hs]
    apply Ideal.sum_mem
    intro t _
    by_cases ht : iota t = m • iota lam
    · have ht' : chartMonomial J t ∈ x.asIdeal := by
        by_contra h'
        exact hx (chart_le J iota lam ⟨m, hm, ht⟩ h')
      obtain ⟨f, hf⟩ := exists_weightClass J t a
      rw [hf, weightClass_eq_chartMonomial_mul]
      exact x.asIdeal.mul_mem_right _ ht'
    · rw [weightProjector_mem J iota _ ha ht]
      exact x.asIdeal.zero_mem

/-- Constants in K restrict through the coordinate ring. -/
instance semistableAlgebra : Algebra K S :=
  Algebra.compHom S (algebraMap K Q)

/-- Restriction of a polynomial class to the open as a regular function. -/
def restrictFibre : Q →ₐ[K] S where
  __ := algebraMap Q S
  commutes' _ := rfl

/-- Stability of the open for pullbacks which scale each chart equation. -/
theorem preserves_semistable (F : Q →ₐ[K] Q)
    (hF : ∀ t, ∃ c : Kˣ, F (chartMonomial J t) = (c : K) • chartMonomial J t) :
    (U).carrier ⊆ PrimeSpectrum.comap F.toRingHom ⁻¹' (U).carrier := by
  intro x hx
  obtain ⟨⟨t, ht⟩, h⟩ := Opens.mem_iSup.mp (show x ∈ U from hx)
  change PrimeSpectrum.comap F.toRingHom x ∈ U
  apply chart_le J iota lam ht
  change F (chartMonomial J t) ∉ x.asIdeal
  obtain ⟨c, hc⟩ := hF t
  rw [hc]
  intro hmem
  have h' := x.asIdeal.smul_of_tower_mem ((c : K)⁻¹) hmem
  rw [inv_smul_smul₀ c.ne_zero] at h'
  exact h h'

/-- The pullback is the structure sheaf map for the induced map of spectra. -/
def openPull (F : Q →ₐ[K] Q)
    (hF : ∀ t, ∃ c : Kˣ, F (chartMonomial J t) = (c : K) • chartMonomial J t) :
    S →ₐ[K] S where
  __ := StructureSheaf.comap F.toRingHom U U (preserves_semistable J iota lam F hF)
  commutes' c := by
    change StructureSheaf.comap F.toRingHom U U (preserves_semistable J iota lam F hF)
      (algebraMap Q S (algebraMap K Q c)) =
      algebraMap Q S (algebraMap K Q c)
    rw [Regular.pull_algebraMap]
    exact congrArg (algebraMap Q S) (F.commutes c)

theorem openPull_restrict (F : Q →ₐ[K] Q)
    (hF : ∀ t, ∃ c : Kˣ, F (chartMonomial J t) = (c : K) • chartMonomial J t) (a : Q) :
    openPull J iota lam F hF (restrictFibre J iota lam a) =
      restrictFibre J iota lam (F a) :=
  Regular.pull_algebraMap F.toRingHom (preserves_semistable J iota lam F hF) a

theorem torusPull_chart (k : Multiplicative Y →* Kˣ) (t : ι → ℤ) :
    torusPull J iota k (chartMonomial J t) =
      (k (ofAdd (iota t)) : K) • chartMonomial J t := by
  unfold chartMonomial
  rw [torusPull_mk, polynomialPull_monomial, difference_minimalExp]
  exact (map_smul (Ideal.Quotient.mkₐ K (extendedIdeal J)) _ _)

/-- Pullback on regular functions by the reducing torus. -/
def reducingPull (k : Multiplicative Y →* Kˣ) : S →ₐ[K] S :=
  openPull J iota lam (torusPull J iota k) (fun t => ⟨_, torusPull_chart J iota k t⟩)

theorem reducingPull_restrict (k : Multiplicative Y →* Kˣ) (a : Q) :
    reducingPull J iota lam k (restrictFibre J iota lam a) =
      restrictFibre J iota lam (torusPull J iota k a) :=
  openPull_restrict J iota lam _ _ a

/-- Global sections of the character line in the quotient presentation.
The pullback convention gives the positive character mν in this equation. -/
def descentSections (m : ℕ) : Submodule K S where
  carrier := {s | ∀ k : Multiplicative Y →* Kˣ,
    reducingPull J iota lam k s = (k (ofAdd (m • iota lam)) : K) • s}
  zero_mem' := by intro k; rw [map_zero, smul_zero]
  add_mem' := by
    intro x y hx hy k
    rw [map_add, hx k, hy k, smul_add]
  smul_mem' := by
    intro c x hx k
    rw [map_smul, hx k, smul_comm]

end Cutting.Hypertoric

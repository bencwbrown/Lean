module

public import Cutting.Hypertoric.ChartEvaluation
public import Cutting.Hypertoric.TestPoints

/-!
# Descent on algebra-valued points

On every chart, test the section at pairs of A-points related by an
A-valued torus element. This includes families over nonreduced bases.
For the converse it is enough to test the universal point on D(p_λ)
and its translate, and then use injectivity on this chart.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open AlgebraicGeometry PrimeSpectrum TopologicalSpace MvPolynomial Multiplicative

universe u v

variable {ι : Type u} {K : Type v} {Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J
local notation "Oₛ" => Regular (semistableOpen J iota lam)
local notation "res" => restrictFibre J iota lam
local notation "q" => Ideal.Quotient.mk (extendedIdeal J)

/-- The character descent equation on each chart, in coordinates on the fibre.
The sign is positive on the z coordinates and negative on the w coordinates. -/
def ChartDescent (m : ℕ) (s : Oₛ) : Prop :=
  ∀ (A : Type (max u v)) [CommRing A] [Algebra K A]
    (t : ι → ℤ) (ht : PositiveChart iota lam t) (x y : (Q) →ₐ[K] A)
    (hx : IsUnit (x (chartMonomial J t))) (hy : IsUnit (y (chartMonomial J t)))
    (k : Multiplicative Y →* Aˣ),
    (∀ i : ι ⊕ ι, y (q (X i)) =
      (k (ofAdd (iota (difference (Finsupp.single i 1)))) : A) * x (q (X i))) →
    chartEval J iota lam ht y hy s =
      (k (ofAdd (m • iota lam)) : A) * chartEval J iota lam ht x hx s

/-- Restricting a class of the right character gives descent in families. -/
theorem chartDescent_restrict (m : ℕ) {a : Q}
    (ha : a ∈ semiInvariant J iota (m • iota lam)) :
    ChartDescent J iota lam m (res a) := by
  intro A _ _ t ht x y hx hy k h
  rw [chartEval_restrict, chartEval_restrict]
  exact semiInvariant_eval J iota _ x y k h ha

variable [(extendedIdeal J).IsPrime]

/-- Test on the coordinate ring of one dense chart to recover the
pullback equation on the whole open. -/
theorem mem_of_chartDescent (m : ℕ) {s : Oₛ} (hs : ChartDescent J iota lam m s) :
    s ∈ descentSections J iota lam m := by
  intro k
  let A := Regular (basicOpen (chartMonomial J lam))
  let _ : Algebra K A := Algebra.compHom A (algebraMap K Q)
  have ht := positiveChart_lift iota lam
  let φ : Oₛ →ₐ[K] A :=
    { __ := Regular.restrict (chart_le J iota lam ht)
      commutes' := fun _ => rfl }
  let ψ := φ.comp (reducingPull J iota lam k)
  let x := φ.comp (res)
  let y := ψ.comp (res)
  let kA : Multiplicative Y →* Aˣ := (Units.map (algebraMap K A).toMonoidHom).comp k
  have hx : IsUnit (x (chartMonomial J lam)) :=
    IsLocalization.Away.algebraMap_isUnit (S := A) (chartMonomial J lam)
  have hy : IsUnit (y (chartMonomial J lam)) := by
    change IsUnit (φ (reducingPull J iota lam k (res (chartMonomial J lam))))
    rw [reducingPull_restrict, torusPull_chart, map_smul, map_smul,
      Algebra.smul_def]
    exact (kA (ofAdd (iota lam))).isUnit.mul hx
  have hxy : ∀ i : ι ⊕ ι, y (q (X i)) =
      (kA (ofAdd (iota (difference (Finsupp.single i 1)))) : A) * x (q (X i)) := by
    intro i
    change φ (reducingPull J iota lam k (res (q (X i)))) = _
    rw [reducingPull_restrict, torusPull_X, map_smul, map_smul, Algebra.smul_def]
    rfl
  have e := hs A lam ht x y hx hy kA hxy
  rw [chartEval_unique J iota lam ht y hy ψ (fun _ => rfl),
    chartEval_unique J iota lam ht x hx φ (fun _ => rfl)] at e
  apply Regular.restrict_injective (chartMonomial_ne_zero J lam) (chart_le J iota lam ht)
  change ψ s = φ ((k (ofAdd (m • iota lam)) : K) • s)
  rw [map_smul, Algebra.smul_def]
  exact e

/-- Equivariant sections defined by pullbacks satisfy the full algebraic
descent equation, and conversely. -/
theorem chartDescent_iff (hsep : SeparatesWeights K Y) (m : ℕ) (s : Oₛ) :
    ChartDescent J iota lam m s ↔ s ∈ descentSections J iota lam m := by
  refine ⟨mem_of_chartDescent J iota lam m, fun hs => ?_⟩
  obtain ⟨a, ⟨ha, rfl⟩, _⟩ := extend_section J iota lam hsep m hs
  exact chartDescent_restrict J iota lam m ha

end Cutting.Hypertoric

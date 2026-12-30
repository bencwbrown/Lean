module

public import Cutting.Degeneration.FSCharts

/-!
# The projective model for the reduced integrable systems

Fix the first homogeneous coordinate and rotate all the others.
In the application the fixed coordinate is the radial variable,
and the rotating coordinates consist of y and the entries of U.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open Filter Topology
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

def weight (r : ℝ) (j : κ) (z : V κ) : ℝ := r * Complex.normSq (z.2 j) / sq z

def toricMoment (r : ℝ) (p : Projectivization ℂ (V κ)) (j : κ) : ℝ :=
  weight r j p.rep

def momentSimplex (κ : Type*) [Fintype κ] (r : ℝ) : Set (κ → ℝ) :=
  {m | (∀ j, 0 ≤ m j) ∧ ∑ j, m j ≤ r}

def toricOpen (κ : Type*) [Fintype κ] : Set (Projectivization ℂ (V κ)) :=
  ⋂ i : Option κ, chartDomain i

open scoped Classical in
/-- Infinitesimal rotation in period-one coordinates. -/
def spin (j : κ) (z : V κ) : V κ :=
  (0, fun k => if k = j then (2 * Real.pi : ℂ) * Complex.I * z.2 k else 0)

/-- Write the derivative of the homogeneous rotation in chart i. -/
def spinChart (i : Option κ) (j : κ) (w : κ → ℂ) : κ → ℂ :=
  fderiv ℝ (dehom i) (chartLift i w) (spin j (chartLift i w))

end Cutting.Degeneration.Hopf

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A diagonal action with one homogenising variable

A coordinate indexed by none is the tag of the semi-invariant ring.
It has the negative of the chosen character as its weight. In the
moment equation its coefficient is one, independently of its modulus.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration

variable {I J : Type} [Fintype I]

def mass (x : Option I → ℂ) : Option I → ℝ
  | none => 1
  | some i => Complex.normSq (x (some i)) / 2

def Balanced (W : J → Option I → ℤ) (x : Option I → ℂ) : Prop :=
  ∀ j, ∑ i, (W j i : ℝ) * mass x i = 0

def Neutral (W : J → Option I → ℤ) (n : Option I → ℕ) : Prop :=
  ∀ j, ∑ i, W j i * (n i : ℤ) = 0

def SameMonomials (W : J → Option I → ℤ) (x y : Option I → ℂ) : Prop :=
  ∀ n, Neutral W n → (∏ i, x i ^ n i) = ∏ i, y i ^ n i

end Cutting.Degeneration

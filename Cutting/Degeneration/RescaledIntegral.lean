module

public import Cutting.Degeneration.TimePrimitive
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Rescaling the integral equation

The implicit equation is posed on a fixed unit interval. A single
change of variable handles both a trajectory and its variation.
-/

@[expose] public noncomputable section

open Filter Topology
namespace Cutting.Degeneration.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E]

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The embedding as constant paths. -/
def constPath : E →L[ℝ] C(Time 1,E) := ContinuousLinearMap.const (R := ℝ) (Time 1)

/-- Reading a path at physical time t when the scale is c. -/
def readPath (c t : ℝ) : C(Time 1,E) →L[ℝ] E :=
  ContinuousMap.evalCLM ℝ (timeProj 1 (t / c))

theorem rescaled_integral {c : ℝ} (hc : 0 < c) {x : E} {q k : C(Time 1,E)}
    (hq : q = constPath x + c • primitive 1 E k) :
    readPath c 0 q = x ∧ ∀ t ∈ Set.Ioo (-c) c,
      HasDerivAt (fun s => readPath c s q) (readPath c t k) t := by
  rw [hq]
  constructor
  · change x + c • primitive 1 E k (timeProj 1 (0 / c)) = x
    simp
  intro t ht
  have h : t / c ∈ Set.Ioo (-(1 : ℝ)) 1 :=
    ⟨(lt_div_iff₀ hc).mpr (by simpa using ht.1),
      (div_lt_iff₀ hc).mpr (by simpa using ht.2)⟩
  have hd := (primitive_hasDerivAt k h).scomp t ((hasDerivAt_id' t).div_const c)
  have hd' := (hd.const_smul c).const_add x
  rw [smul_smul, mul_one_div_cancel hc.ne', one_smul] at hd'
  exact hd'

end Cutting.Degeneration.Transport

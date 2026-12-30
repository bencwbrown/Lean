module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Contraction on a symplectic tangent space

A covector determines a unique tangent vector by contraction in
the first slot. This includes the differential of a Hamiltonian.
-/

@[expose] public noncomputable section

open scoped Manifold

namespace Cutting.Degeneration.Transport

variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] {x : M}

local notation "T" => TangentSpace 𝓘(ℝ,F) x

theorem tangent_duality (ω : T [⋀^Fin 2]→L[ℝ] ℝ)
    (nd : ∀ u : T, (∀ v : T, ω ![u,v] = 0) → u = 0) :
    ∃ b : T ≃L[ℝ] (T →L[ℝ] ℝ), ∀ u v : T, b u v = ω ![u,v] := by
  let c (u : T) := ω.toContinuousLinearMap ![u,0] 1
  have hc (u v : T) : c u v = ω ![u,v] := by
    change ω (Function.update ![u,0] 1 v) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  let B : T →ₗ[ℝ] (T →L[ℝ] ℝ) :=
    { toFun := c
      map_add' := by
        intro u w
        apply ContinuousLinearMap.ext
        intro v
        change c (u + w) v = c u v + c w v
        rw [hc,hc,hc]
        exact ω.toAlternatingMap.map_vecCons_add ![v] u w
      map_smul' := by
        intro r u
        apply ContinuousLinearMap.ext
        intro v
        change c (r • u) v = r • c u v
        rw [hc,hc]
        exact ω.toAlternatingMap.map_vecCons_smul ![v] r u }
  have hi : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro u hu
    apply nd
    intro v
    rw [← hc]
    exact DFunLike.congr_fun hu v
  have hd : Module.finrank ℝ T = Module.finrank ℝ (T →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (T →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (T →L[ℝ] ℝ)).finrank_eq,
      Module.finrank_linearMap_self]
  exact ⟨(B.linearEquivOfInjective hi hd).toContinuousLinearEquiv,hc⟩

theorem tangent_vector_unique (ω : T [⋀^Fin 2]→L[ℝ] ℝ)
    (nd : ∀ u : T, (∀ v : T, ω ![u,v] = 0) → u = 0) (α : T →L[ℝ] ℝ) :
    ∃! u : T, ∀ v : T, ω ![u,v] = α v := by
  obtain ⟨b,hb⟩ := tangent_duality ω nd
  refine ⟨b.symm α,fun v => ?_,fun u hu => ?_⟩
  · rw [← hb,b.apply_symm_apply]
  apply b.injective
  rw [b.apply_symm_apply]
  exact ContinuousLinearMap.ext fun v => (hb u v).trans (hu v)

end Cutting.Degeneration.Transport

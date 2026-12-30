module

public import Cutting.Degeneration.AffineBalances
public import Cutting.Degeneration.WallRank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# From a simple real arrangement to complex wall rank

At a common zero, independence of the real normals allows us to
prescribe their values arbitrarily. Apply this twice to the real and
imaginary parts of the requested complex values. A compatible choice
of coordinates on the axis then gives the required complex lift.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι σ : Type} {n : ℕ}

private theorem prescribe_forms [Fintype σ] {I : Type}
    {v : I → (σ → ℝ) →ₗ[ℝ] ℝ} (h : LinearIndependent ℝ v) (y : I → ℝ) :
    ∃ a : σ → ℝ, ∀ i, v i a = y i := by
  obtain ⟨g,hg⟩ := (Finsupp.linearCombination ℝ v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let m := (Finsupp.linearCombination ℝ y).comp g
  refine ⟨(Module.evalEquiv ℝ (σ → ℝ)).symm m,fun i => ?_⟩
  have hi : g (v i) = Finsupp.single i 1 := by
    simpa using DFunLike.congr_fun hg (Finsupp.single i (1 : ℝ))
  rw [Module.apply_evalEquiv_symm_apply]
  simp [m,hi]

theorem arrangement_dimension [Fintype σ] (e : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n)) :
    Fintype.card σ = n+1 := by
  simpa [Axis,Module.finrank_prod,Module.finrank_pi,add_comm] using e.finrank_eq

theorem arrangement_injective {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} (hU : Function.Injective U)
    {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} (e : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n))
    (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (U v i : ℂ)) :
    Function.Injective L := by
  have formula (z : σ → ℂ) (i : ι) :
      L (e z) i = (U (fun j => (z j).re) i : ℂ) + Complex.I * (U (fun j => (z j).im) i : ℂ) := by
    have hz : z = (fun j => ((z j).re : ℂ)) + Complex.I • (fun j => ((z j).im : ℂ)) := by
      funext j
      rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm,Complex.re_add_im]
    conv_lhs => rw [hz]
    rw [map_add,map_smul,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,he]
  intro x y h
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  have hv (i : ι) := ((formula u i).symm.trans (congrFun h i)).trans (formula v i)
  have hr : (fun j => (u j).re) = fun j => (v j).re := by
    apply hU
    funext i
    simpa using congrArg Complex.re (hv i)
  have hi : (fun j => (u j).im) = fun j => (v j).im := by
    apply hU
    funext i
    simpa using congrArg Complex.im (hv i)
  exact congrArg e (funext fun j => Complex.ext (congrFun hr j) (congrFun hi j))

theorem arrangement_wallRank [Fintype ι] [Fintype σ]
    (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) (d : ℝ)
    {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} (e : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n))
    (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (U v i : ℂ))
    (hs : ∀ x : σ → ℝ, LinearIndependent ℝ
      (fun i : {i // U x i + (lam i : ℝ) = 0} => (LinearMap.proj i.val).comp U)) :
    WallRank L (affineBalances U lam ∩ {ℓ | realSlack ℓ ≤ d}) := by
  rintro _ ⟨⟨x,rfl⟩,_⟩ y
  obtain ⟨a,ha⟩ := prescribe_forms (hs x) (fun i => (y i.val).re)
  obtain ⟨b,hb⟩ := prescribe_forms (hs x) (fun i => (y i.val).im)
  refine ⟨e (fun j => (a j : ℂ)) + Complex.I • e (fun j => (b j : ℂ)),fun i hi => ?_⟩
  have hra : U a i = (y i).re := ha ⟨i,hi⟩
  have hib : U b i = (y i).im := hb ⟨i,hi⟩
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,he,hra,hib,
    mul_comm,Complex.re_add_im]

end Cutting.Degeneration.Transport


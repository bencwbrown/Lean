module

public import Cutting.Degeneration.Theorem31GIT
public import Cutting.Degeneration.Theorem31Arrangement

/-!
# The transport on the complex points of the algebraic fibres

Conjugate the already constructed transport by evaluation at each
end. Its formula on moment-level representatives identifies the
map without choosing any sections of the compact quotients.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

variable {σ : Type} [Nonempty ι] [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 1400000 in
theorem theorem31_proj
    (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) (d : ℕ) (hd : 0 < d)
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ C : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ C)
    (hnormal : ∀ i, ∃ v, U v i ≠ 0)
    (W : σ → ι → ℤ) (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
    (hgen : ∀ u : σ → ℤ, ∃ b : ι → ℤ, ∀ j, ∑ i, W j i * b i = u j)
    (hs : ∀ x : σ → ℝ, LinearIndependent ℝ
      (fun i : {i // U x i + (lam i : ℝ) = 0} => (LinearMap.proj i.val).comp U))
    (L : Axis (Fin n) →L[ℂ] (ι → ℂ))
    (e₀ : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n))
    (he₀ : ∀ v : σ → ℝ, ∀ i, L (e₀ (fun j => (v j : ℂ))) i = (U v i : ℂ))
    (hc : ∀ i, L (1,0) i ≠ 0) :
    let E := affineBalances U lam
    let K := (phaseMap W).ker
    let A := axisMatrix L
    let D := latticeMap W
    let hU := affineBalances_injective U lam hne hbox
    ∃ R, ∃ C : CutFrame L A (L (1,0)) R,
    ∃ e : ∀ t : ℝ, FibreComparison C D lam d E K t,
    ∃ hL : Function.Injective L, ∃ F, ∃ H : CutFlow L E d F,
    ∃ f : CutOrbit L E d 1 K → CutOrbit L E d 0 K, CutTransport hL rfl hc K H f ∧
    ∃ g : AnalyticCut A D lam d 1 → AnalyticCut A D lam d 0,
      Continuous g ∧ Function.Surjective g ∧
      (∀ x, g ((e 1).proj (cutMk K x)) = (e 0).proj (cutMk K (H.toCentral hL rfl hc x))) ∧
      Continuous (splitMoments lam hU f ∘ (e 1).proj.symm) ∧
      range (splitMoments lam hU f ∘ (e 1).proj.symm) = cutPolytope U lam d (n+1) ∧
      ∃ φ : FibrePoints A D lam d 1 → FibrePoints A D lam d 0,
        Function.Surjective φ ∧ (∀ x, φ ((e 1).fibre x) = (e 0).fibre (f x)) ∧
        ∀ p, φ (analyticFibreEquiv A D lam d (e 1).bounded 1 p) =
          analyticFibreEquiv A D lam d (e 0).bounded 0 (g p) := by
  intro E K A D hU
  obtain ⟨_,hL,_,_,F,H,_,_,f,hf,hm,hr,_⟩ :=
    theorem31_arrangement U lam d hd hne hbox hnormal W hw hgen hs L e₀ he₀ hc
  obtain ⟨R,C,⟨e⟩⟩ := theorem31_git U lam d hne hbox W hw hgen L hL hc
  let g := (e 0).proj ∘ f ∘ (e 1).proj.symm
  have hg : Function.Surjective g :=
    (e 0).proj.surjective.comp (hf.onto.comp (e 1).proj.symm.surjective)
  refine ⟨R,C,e,hL,F,H,f,hf,g,(e 0).proj.continuous.comp
    (hf.continuous.comp (e 1).proj.symm.continuous),hg,?_,hm.comp (e 1).proj.symm.continuous,?_,?_⟩
  · intro x
    simp only [g,Function.comp_apply,Homeomorph.symm_apply_apply]
    exact congrArg (e 0).proj (hf.represents x)
  · rw [Set.range_comp, (e 1).proj.symm.surjective.range_eq,Set.image_univ]
    exact hr
  let i := analyticFibreEquiv A D lam d (e 1).bounded 1
  let j := analyticFibreEquiv A D lam d (e 0).bounded 0
  refine ⟨j ∘ g ∘ i.symm,j.surjective.comp (hg.comp i.symm.surjective),?_,?_⟩
  · intro x
    change j (g (i.symm (i ((e 1).proj x)))) = j ((e 0).proj (f x))
    rw [Equiv.symm_apply_apply]
    simp only [g,Function.comp_apply,Homeomorph.symm_apply_apply]
  intro p
  exact congrArg (fun u => j (g u)) (i.symm_apply_apply p)

end Cutting.Degeneration.Transport

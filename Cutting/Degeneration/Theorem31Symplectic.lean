module

public import Cutting.Degeneration.Theorem31Proj
public import Cutting.Degeneration.FixedComparison
public import Cutting.Degeneration.SymplecticProj
public import Cutting.Degeneration.FormComposition
public import Cutting.Degeneration.NondegenerateProj
public import Cutting.Degeneration.CutIsotropic

/-!
# The regular symplectic comparison in Theorem 3.1

For the same evaluations and the same transport as in the Proj
theorem we compare smooth plots and their two-forms. At fixed
regular residual value the chart form on each end is uniquely
determined, including its scale.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

variable {σ : Type} [Nonempty ι] [Fintype σ] [DecidableEq σ]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000 in
theorem theorem31_symplectic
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
    ∃ R, ∃ C : CutFrame L A (L (1,0)) R,
    ∃ e : ∀ t : ℝ, FibreComparison C D lam d E K t,
    ∃ hL : Function.Injective L, ∃ F, ∃ H : CutFlow L E d F,
    ∃ f : CutOrbit L E d 1 K → CutOrbit L E d 0 K, CutTransport hL rfl hc K H f ∧
    ∃ g : AnalyticCut A D lam d 1 → AnalyticCut A D lam d 0,
      Continuous g ∧ Function.Surjective g ∧
      (∀ x, g ((e 1).proj (cutMk K x)) = (e 0).proj (cutMk K (H.toCentral hL rfl hc x))) ∧
      (∀ t, RegularComparison (e t)) ∧ SymplecticProj (e 1) (e 0) g ∧
      (∃ r : (e 1).regular ≃ₜ (e 0).regular, ∀ x, (r x).val = g x.val) ∧
      (∀ t, ∀ a : cutLocus L E d t, RegularLevel (balance a.val) d →
        NondegenerateAt W (e t) a ∧
          ∀ v, (ReducedTangent L W a.val v ∧
            ∀ w, ReducedTangent L W a.val w → flatForm ι (Fin n) ![v,w] = 0) ↔
              v ∈ gaugePlane W a.val) ∧
      ∀ ℓ, ∀ hℓ : ℓ ∈ E, ∀ hr : RegularLevel ℓ d, ∀ Ω : ChartForms (Fin n),
        (ProjRepresents (e 1) hℓ (sourcePresentation hL hr rfl hc) Ω ↔
          Ω = (fun i => ((d : ℝ) - realSlack ℓ) • fsChart i)) ∧
        (ProjRepresents (e 0) hℓ (centralPresentation hL hr rfl hc) Ω ↔
          Ω = (fun i => ((d : ℝ) - realSlack ℓ) • fsChart i)) := by
  intro E K A D
  obtain ⟨R,C,e,hL,F,H,f,hf,g,hg,ho,he,_⟩ :=
    theorem31_proj U lam d hd hne hbox hnormal W hw hgen hs L e₀ he₀ hc
  choose B hb using fun k : σ => hgen (fun j => if j = k then 1 else 0)
  have hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0 := fun j k => hb k j
  have hcomp (t : ℝ) : RegularComparison (e t) :=
    fun a _ ha => regular_comparison hw B hsplit (e t) a ha
  have hA := affineBalances_compact U lam (d : ℝ) hne hbox
  have hr := arrangement_wallRank U lam (d : ℝ) e₀ he₀ hs
  have hu := cutFlow_unique hL hA hr
  refine ⟨R,C,e,hL,F,H,f,hf,g,hg,ho,he,hcomp,
    hf.symplectic_proj hu (hcomp 1) (hcomp 0) he,?_,?_,?_⟩
  · let i (t) : (e t).regular ≃ₜ regularCut L E d t K :=
      (e t).proj.symm.subtype (fun _ => Iff.rfl)
    let r := H.regularCutHomeo hL hu rfl hc hA K hf.continuous hf.represents
    refine ⟨((i 1).trans r).trans (i 0).symm,fun x => ?_⟩
    change (e 0).proj (f ((e 1).proj.symm x.val)) = g x.val
    obtain ⟨p,hp⟩ := cutMk_surjective K ((e 1).proj.symm x.val)
    rw [← hp,hf.represents,← he,hp,Homeomorph.apply_symm_apply]
  · intro t a h
    exact ⟨nondegenerate_proj hw B hsplit hL (e t) a h,fun _ => cut_radical_iff hL h a.property.1⟩
  intro ℓ hℓ h
  exact projected_reductions (e 1) (e 0) (fun a x => hcomp 1 a x)
    (fun a x => hcomp 0 a x) hL rfl hc hℓ h

end Cutting.Degeneration.Transport

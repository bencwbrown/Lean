module

public import Cutting.Degeneration.Theorem31Atlas
public import Cutting.Degeneration.FibreSymplectic
public import Cutting.Degeneration.HamiltonianAction

/-!
# Theorem 3.1 with the intrinsic symplectic form

The form is a smooth section of the alternating bundle over each
regular quotient. Its pullback along lifted plots characterises
it uniquely. The same continuous endpoint map pulls it back on
the regular loci. The split moments commute for this form, and their
fields are the derivatives of the period-one rotations.
-/

@[expose] public noncomputable section

open Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

variable {σ : Type} [Nonempty ι] [Fintype σ] [DecidableEq σ]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000 in
theorem theorem31_intrinsic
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
    let V := CutModel σ (Fin n)
    ∃ R, ∃ C : CutFrame L A (L (1,0)) R,
    ∃ e : ∀ t : ℝ, FibreComparison C D lam d E K t,
    ∃ hL : Function.Injective L, ∃ F, ∃ H : CutFlow L E d F,
    ∃ f : CutOrbit L E d 1 K → CutOrbit L E d 0 K, CutTransport hL rfl hc K H f ∧
    ∃ g : AnalyticCut A D lam d 1 → AnalyticCut A D lam d 0,
      Continuous g ∧ Function.Surjective g ∧
      (∀ x, g ((e 1).proj (cutMk K x)) = (e 0).proj (cutMk K (H.toCentral hL rfl hc x))) ∧
      (∀ t, RegularComparison (e t)) ∧ SymplecticProj (e 1) (e 0) g ∧
      Module.finrank ℝ V = 4 * Fintype.card σ ∧
      (∀ t, (T2Space (regularCut L E d t K) ∧
          SecondCountableTopology (regularCut L E d t K)) ∧
        (T2Space (e t).gitRegular ∧ SecondCountableTopology (e t).gitRegular) ∧
        (T2Space (e t).regular ∧ SecondCountableTopology (e t).regular)) ∧
      ∃ J : ∀ t, FibreAtlas (e t) V,
        (∀ t, (J t).compact.HasSections ∧ (J t).git.HasSections ∧ (J t).proj.HasSections) ∧
        (∀ t, FibreSymplectic (J t)) ∧
        Continuous (splitMoments lam hU f) ∧
        range (splitMoments lam hU f) = cutPolytope U lam d (n+1) ∧
        IsOpen (sourceInterior f) ∧ Dense (sourceInterior f) ∧
        RegularHamiltonians hU f (J 1).compact (J 1).compactForm ∧
        (∃ hreg : sourceInterior f ⊆ regularCut L E d 1 K,
         ∃ B : σ → ι → ℤ, ∃ hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0,
         ∃ r : sourceInterior f ≃ₜ centralOpenOrbit L E d K,
           (∀ x, (r x).val = f x.val) ∧ DenseHamiltonian hL hU B hsplit r ∧
           GeneratesMoments B hsplit hU r hreg (J 1).compact (J 1).compactForm) ∧
        (letI := (J 1).proj.charts
         letI := (J 0).proj.charts
         ∃ j : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) (e 1).regular (e 0).regular ∞,
           (∀ x, (j x).val = g x.val) ∧
           tangentPull (J 0).proj.reducedForm j = (J 1).proj.reducedForm) := by
  intro E K A D hU V
  obtain ⟨R,C,e,hL,F,H,f,hf,g,hg,ho,he,hcomp,hsp,hv,ht,J,hsec,hcJ,j,hj,hpull⟩ :=
    theorem31_atlas U lam d hd hne hbox hnormal W hw hgen hs L e₀ he₀ hc
  choose B hb using fun k : σ => hgen (fun j => if j = k then 1 else 0)
  have hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0 := fun j k => hb k j
  have hA := affineBalances_compact U lam (d : ℝ) hne hbox
  have hr := arrangement_wallRank U lam (d : ℝ) e₀ he₀ hs
  have hreg := affineBalances_regular U lam (Nat.cast_pos.mpr hd) hne hnormal
  have hm := hf.polytope lam hU
  obtain ⟨r,hr'⟩ := hf.interior_homeomorph hA hr
  have hD := hf.denseHamiltonian B hw hsplit r hr' hU hA hr hreg
  let _ := (J 1).proj.charts
  let _ := (J 0).proj.charts
  exact ⟨R,C,e,hL,F,H,f,hf,g,hg,ho,he,hcomp,hsp,hv,ht,J,hsec,
    fun t => fibre_symplectic hw (J t) (hcJ t).1 (hcJ t).2,hm.1,hm.2,hf.sourceInterior_open,
    hf.sourceInterior_dense hA hr (affineBalances_convex U lam) hreg,
    hf.regular_hamiltonians B hw hsplit hU (J 1).compact (J 1).compactForm
      (Module.finrank_fin_fun ℝ),
    ⟨hf.sourceInterior_regular,B,hsplit,r,hr',hD,
      hf.generates_moments B hw hsplit hU r (J 1).compact (J 1).compactForm hD⟩,j,hj,
    hpull.tangent (j.mdifferentiable (by simp))⟩

end Cutting.Degeneration.Transport

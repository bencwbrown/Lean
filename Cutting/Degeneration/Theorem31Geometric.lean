module

public import Cutting.Degeneration.PartIIRegularity
public import Cutting.Degeneration.FibreResidual
public import Cutting.Degeneration.Theorem31Intrinsic

/-!
# Theorem 3.1 from the geometric hypotheses of Part II

The input consists of the integral normals, their lift, the bounded
base region, the two regular values and the positive integral level.
The proof chooses the axis. The regular locus of the resulting atlas
is exactly the inverse image of the regular residual values in the
original cut. The same transport gives the reduced system on each one.
-/

@[expose] public noncomputable section

open Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

variable {σ : Type} [Nonempty ι] [Fintype σ] [DecidableEq σ]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

/-- The quotient tangent test supplies every fixed-level hypothesis,
including the one used to reverse the flow on the entire level. -/
theorem theorem31_geometric
    (W : σ → ι → ℤ) (lam : ι → ℤ) (P : PartIIData W lam)
    (hdim : Fintype.card σ = n+1)
    (hν : HyperDualRegular (normalMap W) lam)
    (d : ℕ) (hd : 0 < d) (hcut : RotationQuotientRegular (normalMap W) lam d) :
    let U := normalMap W
    let E := affineBalances U lam
    let K := (phaseMap W).ker
    let hU := P.injective
    CombinedCutRegular U lam d ∧
    (∀ x, ResidualQuotientRegular hU lam d x ↔
      RegularLevel (fun i => U x i + (lam i : ℝ)) d) ∧
    ∃ L : Axis (Fin n) →L[ℂ] (ι → ℂ), ∃ e₀ : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n),
    (∀ v : σ → ℝ, ∀ i, L (e₀ (fun j => (v j : ℂ))) i = (U v i : ℂ)) ∧
    ∃ hc : ∀ i, L (1,0) i ≠ 0,
    WallRank L (E ∩ {ℓ | realSlack ℓ ≤ d}) ∧
    (∀ t : ℝ, ∀ p ∈ cutLocus L E d t,
      Set.Finite {g : (ι → Circle) × Circle | g.1 ∈ K ∧
        rotateAmbient (Fin n) (fun i => g.1 i) g.2 g.2 p = p}) ∧
    (∀ t x, ResidualRegular L lam hU K d t x ↔ ResidualQuotientRegular hU lam d x) ∧
    (∀ t, ∀ y : CutOrbit L E d t K, y ∈ regularCut L E d t K ↔
      ResidualQuotientRegular hU lam d (residualMoment lam hU K y)) ∧
    let A := axisMatrix L
    let D := latticeMap W
    let V := CutModel σ (Fin n)
    ∃ R, ∃ C : CutFrame L A (L (1,0)) R,
    ∃ e : ∀ t : ℝ, FibreComparison C D lam d E K t,
    ∃ hL : Function.Injective L, ∃ F, ∃ H : CutFlow L E d F,
    ∃ f : CutOrbit L E d 1 K → CutOrbit L E d 0 K, CutTransport hL rfl hc K H f ∧
    (∀ y, (splitMoments lam hU f y).1 = residualMoment lam hU K y) ∧
    (∀ x, ResidualQuotientRegular hU lam d x →
      let ℓ := fun i => U x i + (lam i : ℝ)
      RegularFamily L ℓ d ∧
      ∃ hr : RegularLevel ℓ d, RegularIntegrable hL hr rfl hc ∧
        (∀ a : levelAt L ℓ d 1,
          cutMomentMap L E d K (f (cutMk K (cutInclusion (A := E) ⟨x,rfl⟩ a))) =
            (ℓ,reducedMoments hL hr rfl hc (jointMk a)))) ∧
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
        (∀ t, FibreResidual hU (J t)) ∧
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
  intro U E K hU
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hc' := hν.cut_iff.mp hcut
  obtain ⟨L,e₀,he₀,hc⟩ := P.axis hdim
  have hi := arrangement_injective hU e₀ he₀
  refine ⟨hc',P.residual_iff hd',L,e₀,he₀,hc,hν.wallRank e₀ he₀ d,
    fun _ _ hp => hc'.finite_cut_stabiliser W (normalMap_apply W) e₀ he₀ hp,
    fun t => P.family_iff hi hd' t K,fun _ => P.regularCut_iff hd',?_⟩
  intro A D V
  obtain ⟨R,C,e,hL,F,H,f,hf,g,hg,ho,he,hcomp,hsp,hv,ht,J,hsec,hform,hrest⟩ :=
    theorem31_intrinsic U lam d hd P.hne P.hbox P.hnormal W (normalMap_apply W) P.hgen
      (hyperDualRegular_iff_simple.mp hν) L e₀ he₀ hc
  refine ⟨R,C,e,hL,F,H,f,hf,?_,?_,g,hg,ho,he,hcomp,hsp,hv,ht,J,hsec,hform,
    fun t => fibre_residual hL hU (J t),hrest⟩
  · intro y
    obtain ⟨a,rfl⟩ := cutMk_surjective K y
    exact congrArg (residualLabel lam hU) (hf.balance_eq a)
  · intro x hx ℓ
    have hr : RegularLevel ℓ d := (P.residual_iff hd' x).mp hx
    exact ⟨regularFamily hL hr,hr,regularIntegrableSystem hL hr rfl hc,
      fun a => (hf.regular ⟨x,rfl⟩ hr a).2⟩

end Cutting.Degeneration.Transport

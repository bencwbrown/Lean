module

public import Cutting.Degeneration.GITClosure
public import Cutting.Degeneration.CutProjection
public import Cutting.Degeneration.FrameExists
public import Cutting.Degeneration.FamilyPoint
public import Cutting.Degeneration.CentralToricPoints
public import Cutting.Degeneration.ArrangementRank

/-!
# The comparison between the two theorems

Use the same lattice, lift, cutting degree and complex equations as
the arrangement. In each real fibre, the GIT quotient and the
complex points of the specialised Proj carry their classical
topologies. The final equivalences target actual scheme morphisms.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {A : ι → Fin n → ℂ}
  {c : ι → ℂ} {R : (ι → ℂ) →L[ℂ] Axis (Fin n)} {t : ℝ}
variable {M : Type} [AddCommGroup M] {P : ι → ι → ℤ} {D : M →+ (ι → ℤ)} {lam : ι → ℤ}
  {E : Set (ι → ℝ)} {K : Subgroup (ι → Circle)}

open AlgebraicGeometry CategoryTheory

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false

abbrev FibrePoints (A : ι → Fin n → ℂ) (D : M →+ (ι → ℤ)) (lam : ι → ℤ)
    (d : ℕ) (t : ℝ) :=
  {p : Spec (CommRingCat.of ℂ) ⟶ schemeFibre A D lam d (t : ℂ) //
    p ≫ fibreToBase A D lam d (t : ℂ) = 𝟙 _}

abbrev FamilyPoints (A : ι → Fin n → ℂ) (D : M →+ (ι → ℤ)) (lam : ι → ℤ)
    (d : ℕ) (t : ℝ) :=
  {p : Spec (CommRingCat.of ℂ) ⟶ familyScheme A D lam d //
    p ≫ projFamily A D lam d = parameterPoint (t : ℂ)}

variable {d : ℕ}

def analyticFibreEquiv (A : ι → Fin n → ℂ) (D : M →+ (ι → ℤ)) (lam : ι → ℤ)
    (d : ℕ) (hb : ∀ x y, (∀ i, (lam + D x) i ≤ (lam + D y) i) → x = y) (t : ℝ) :
    AnalyticCut A D lam d t ≃ FibrePoints A D lam d t :=
  (analyticProjEquiv (R := CutRing A D lam d t) (cutGrade A D lam d t)).trans
    (closedProjFibreEquiv A D lam d hb (t : ℂ))

/-- The homeomorphism to Proj computes the evaluation prime on each
representative. Its underlying map to the relative fibre is fixed by
the pullback comparison of Theorem 2.1. -/
structure FibreComparison (H : CutFrame L A c R) (D : M →+ (ι → ℤ))
    (lam : ι → ℤ) (d : ℕ) (E : Set (ι → ℝ)) (K : Subgroup (ι → Circle)) (t : ℝ) where
  bounded : ∀ x y, (∀ i, (lam + D x) i ≤ (lam + D y) i) → x = y
  semistable : ∀ x : cutLocus L E d t, cutArray 1 x ∈ H.semistableSet D lam d t
  proj : CutOrbit L E d t K ≃ₜ AnalyticCut A D lam d t
  proj_mk : ∀ x : cutLocus L E d t,
    proj (cutMk K x) = H.gitMap D lam d t ⟨cutArray 1 x,semistable x⟩
  quotient : Topology.IsQuotientMap (H.gitMap D lam d t)
  closure_iff : ∀ (x : H.semistableSet D lam d t) (p : cutLocus L E d t),
    p.val ∈ closure (complexOrbit D (H.representative x)) ↔
      proj (cutMk K p) = H.gitMap D lam d t x
  git_iff_closures : ∀ x y : H.semistableSet D lam d t,
    H.gitMap D lam d t x = H.gitMap D lam d t y ↔
      ∃ z : H.semistableSet D lam d t,
        H.representative z ∈ closure (complexOrbit D (H.representative x)) ∧
        H.representative z ∈ closure (complexOrbit D (H.representative y))

namespace FibreComparison

variable {H : CutFrame L A c R} (e : FibreComparison H D lam d E K t)

def gitProj : H.GIT D lam d t ≃ₜ AnalyticCut A D lam d t :=
  Topology.IsQuotientMap.homeomorph
    (f := (⟨H.gitMap D lam d t,H.continuous_gitMap D lam d t⟩ :
      ContinuousMap (H.semistableSet D lam d t) (AnalyticCut A D lam d t))) e.quotient

def git : CutOrbit L E d t K ≃ₜ H.GIT D lam d t :=
  e.proj.trans e.gitProj.symm

theorem git_mk (x : cutLocus L E d t) :
    e.git (cutMk K x) = Quotient.mk _ (⟨cutArray 1 x,e.semistable x⟩ : H.semistableSet D lam d t) := by
  apply e.gitProj.injective
  unfold git
  rw [Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
  exact e.proj_mk x

def fibre : CutOrbit L E d t K ≃ FibrePoints A D lam d t :=
  e.proj.toEquiv.trans (analyticFibreEquiv A D lam d e.bounded t)

def total : CutOrbit L E d t K ≃ FamilyPoints A D lam d t :=
  e.fibre.trans (fibrePointEquiv A D lam d (t : ℂ))

def toric (e₀ : FibreComparison H D lam d E K 0) :
    CutOrbit L E d 0 K ≃
      {p : Spec (CommRingCat.of ℂ) ⟶ Proj (coneGrade D lam d (n+1) ℂ) //
        p ≫ projToBase (coneGrade D lam d (n+1) ℂ) = 𝟙 _} := by
  have hi : Function.Injective D := fun x y h =>
    e₀.bounded x y (by rw [h]; exact fun _ => le_rfl)
  have ef : CutOrbit L E d 0 K ≃ FibrePoints A D lam d 0 := e₀.fibre
  unfold FibrePoints at ef
  rw [Complex.ofReal_zero] at ef
  exact ef.trans (centralToricPoints A D lam d hi)

end FibreComparison

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The comparison is independent of the differential rank assumptions
used in the transport argument. The parameter ranges over the real line. -/
theorem theorem31_git
    (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) (d : ℕ)
    (hne : ∃ p, ∀ i, 0 ≤ U p i + (lam i : ℝ))
    (hbox : ∃ C : ℝ, ∀ p, (∀ i, 0 ≤ U p i + (lam i : ℝ)) → ∀ j, |p j| ≤ C)
    (W : σ → ι → ℤ) (hw : ∀ x i, U x i = ∑ j, x j * (W j i : ℝ))
    (hgen : ∀ u : σ → ℤ, ∃ b : ι → ℤ, ∀ j, ∑ i, W j i * b i = u j)
    (L : Axis (Fin n) →L[ℂ] (ι → ℂ)) (hL : Function.Injective L)
    (hc : ∀ i, L (1,0) i ≠ 0) :
    ∃ R, ∃ H : CutFrame L (axisMatrix L) (L (1,0)) R,
      Nonempty (∀ t : ℝ, FibreComparison H (latticeMap W) lam d
        (affineBalances U lam) (phaseMap W).ker t) := by
  obtain ⟨R,H⟩ := frame_exists hL hc
  choose B hB using fun k : σ => hgen (fun j => if j = k then 1 else 0)
  obtain ⟨P,hi,hr,hp⟩ := exists_cutProjection U lam W hw B (fun j k => hB k j)
  have hw' : CutWeights P (latticeMap W) lam (affineBalances U lam) (phaseMap W).ker :=
    ⟨hi,hr,hp⟩
  have hb := latticeMap_bounded U lam hne hbox W hw
  have hE := affineBalances_compact U lam (d : ℝ) hne hbox
  refine ⟨R,H,⟨fun t => ?_⟩⟩
  have ht := cutLocus_compact_of_slack hL hE t
  let j := analyticProjEquiv (R := CutRing (axisMatrix L) (latticeMap W) lam d t)
    (cutGrade (axisMatrix L) (latticeMap W) lam d t)
  refine ⟨hb,fun x => (hw'.inclusion H x).property,hw'.homeo H ht,?_,hw'.quotient H ht,
    ?_,hw'.git_iff_closures H⟩
  · intro x
    exact j.injective (hw'.homeo_mk H ht x)
  intro x p
  rw [← j.injective.eq_iff]
  exact hw'.closure_iff H x p

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.RegularComparison
public import Cutting.Degeneration.CutTransport
public import Cutting.Degeneration.ReducedTransport

/-!
# The form induced on a fixed regular reduction

A smooth Proj plot with fixed residual balance admits a smooth
moment-level lift with that same balance. The two projections give
the same point of the joint orbit space. Hence testing the chart
forms by Proj plots gives exactly the original reduction identity,
including plots with arbitrary choices of representatives.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}
variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {A : ι → Fin n → ℂ}
  {c c' : ι → ℂ} {R : (ι → ℂ) →L[ℂ] Axis (Fin n)} {t : ℝ}
  {M : Type} [AddCommGroup M] {D : M →+ (ι → ℤ)} {lam : ι → ℤ}
  {E : Set (ι → ℝ)} {K : Subgroup (ι → Circle)} {ℓ : ι → ℝ}
  {d : ℕ} {H : CutFrame L A c R}

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- It suffices here to test plots defined on the projective chart model. -/
def ComparedFibre (e : FibreComparison H D lam d E K t) : Prop :=
  ∀ (f : (Option (Fin n) → ℂ) → CutOrbit L E d t K) x,
    f x ∈ regularCut L E d t K → RegularComparisonAt e f x

/-- The point in Proj is tested for smoothness directly in homogeneous
ratios. No smoothness is required of the chosen representatives p. -/
def ProjRepresents (e : FibreComparison H D lam d E K t) (hℓ : ℓ ∈ E)
    (P : JointOrbit L ℓ d t ≃ₜ Projectivization ℂ (V (Option (Fin n))))
    (Ω : ChartForms (Fin n)) : Prop :=
  ∀ (p : (Option (Fin n) → ℂ) → levelAt L ℓ d t) (x : Option (Fin n) → ℂ),
    let g := fun y => e.projEval (cutInclusion hℓ (p y))
    SmoothCutAt g x → ∀ i, P (jointMk (p x)) ∈ chartDomain i → ∀ u v : Option (Fin n) → ℂ,
    let w := fun y => chartCoord i (P (jointMk (p y)))
    quotientForm e.projEval g x ![u,v] = Ω i (w x) ![fderiv ℝ w x u, fderiv ℝ w x v]

private theorem same_joint (hℓ : ℓ ∈ E) (p : levelAt L ℓ d t) (q : cutLocus L E d t)
    (he : cutMk K q = cutMk K (cutInclusion hℓ p)) :
    ∃ z : levelAt L ℓ d t, z.val = q.val ∧ jointMk z = jointMk p := by
  have hb : balance q.val = ℓ := by
    rw [← cutBalance_mk K q,he,cutBalance_mk]
    exact p.property.1.2.1
  have hz : q.val ∈ levelAt L ℓ d t := by rw [← hb]; exact q.property.1
  obtain ⟨r,_,γ,hr⟩ := (cutMk_eq K _ _).mp he
  exact ⟨⟨q.val,hz⟩,rfl,(jointMk_eq _ _).mpr
    ⟨fun i => r i,γ,fun i => Circle.normSq_coe (r i),Circle.normSq_coe γ,hr⟩⟩

/-- A plot in one residual level lifts within that same level. Its
two-form can be computed from any smooth choice of representatives. -/
theorem ComparedFibre.fixed_plot {e : FibreComparison H D lam d E K t} (hcomp : ComparedFibre e)
    (hℓ : ℓ ∈ E) (hr : RegularLevel ℓ d)
    (p : (Option (Fin n) → ℂ) → levelAt L ℓ d t) (x : Option (Fin n) → ℂ) :
    let g := fun y => e.projEval (cutInclusion hℓ (p y))
    (ContDiffAt ℝ ∞ (fun y => (p y).val) x →
      SmoothCutAt g x ∧ quotientForm e.projEval g x = liftForm (fun y => cutInclusion hℓ (p y)) x) ∧
    (SmoothCutAt g x → ∃ z : (Option (Fin n) → ℂ) → levelAt L ℓ d t,
      z x = p x ∧ ContDiffAt ℝ ∞ (fun y => (z y).val) x ∧
      (∀ y, e.projEval (cutInclusion hℓ (z y)) = g y) ∧ (∀ y, jointMk (z y) = jointMk (p y)) ∧
      quotientForm e.projEval g x = liftForm (fun y => cutInclusion hℓ (z y)) x) := by
  intro g
  let f := fun y => cutMk K (cutInclusion hℓ (p y))
  have h : RegularComparisonAt e f x := by
    apply hcomp f x
    apply (cutMk_mem_regularCut K (cutInclusion hℓ (p x))).mpr
    change RegularLevel (balance (p x).val) d
    rw [(p x).property.1.2.1]
    exact hr
  have he : g = e.proj ∘ f := funext fun y => (e.proj_mk _).symm
  rw [he]
  constructor
  · intro hp
    let q := fun y => cutInclusion hℓ (p y)
    have hq : ContDiffAt ℝ ∞ (fun y => (q y).val) x := hp
    exact ⟨h.proj_smooth.mpr ⟨q,hq,Eventually.of_forall fun _ => rfl⟩,
      (h.pullback q hq (Eventually.of_forall fun _ => rfl)).2.2.self_of_nhds⟩
  intro hs
  obtain ⟨q,hbase,hq,hq'⟩ := h.through hs (cutInclusion hℓ (p x)) rfl
  choose z hz hj using fun y => same_joint hℓ (p y) (q y) (hq' y)
  have hz' : (fun y => (z y).val) = (fun y => (q y).val) := funext hz
  have hz'' : (fun y => cutInclusion hℓ (z y)) = q := funext fun y => Subtype.ext (hz y)
  have hx : z x = p x := Subtype.ext ((hz x).trans (congrArg Subtype.val hbase))
  refine ⟨z,hx,by rwa [hz'],?_,hj,?_⟩
  · intro y
    rw [congrFun hz'' y,Function.comp_apply,← hq' y]
    exact (e.proj_mk _).symm
  rw [hz'']
  exact (h.pullback q hq (Eventually.of_forall hq')).2.2.self_of_nhds

/-- Smoothness of a lift to Proj is read in the affine ratio coordinates,
before dividing by the remaining torus at the fixed residual value. -/
def HasProjLift (e : FibreComparison H D lam d E K t) (hℓ : ℓ ∈ E)
    (f : (Option (Fin n) → ℂ) → JointOrbit L ℓ d t) (x : Option (Fin n) → ℂ) : Prop :=
  ∃ p : (Option (Fin n) → ℂ) → levelAt L ℓ d t,
    SmoothCutAt (fun y => e.projEval (cutInclusion hℓ (p y))) x ∧
    ∀ᶠ y in 𝓝 x, jointMk (p y) = f y

theorem hasProjLift_iff (e : FibreComparison H D lam d E K t) (hcomp : ComparedFibre e)
    (hℓ : ℓ ∈ E) (hr : RegularLevel ℓ d)
    (f : (Option (Fin n) → ℂ) → JointOrbit L ℓ d t) (x : Option (Fin n) → ℂ) :
    HasProjLift e hℓ f x ↔ HasJointLift f x := by
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨z,_,hz,_,hj,_⟩ := (hcomp.fixed_plot hℓ hr p x).2 hp
    refine ⟨z,hz,?_⟩
    filter_upwards [he] with y hy
    exact (hj y).trans hy
  rintro ⟨p,hp,he⟩
  exact ⟨p,((hcomp.fixed_plot hℓ hr p x).1 hp).1,he⟩

theorem JointReduction.proj_lifting (e : FibreComparison H D lam d E K t) (hcomp : ComparedFibre e)
    (hℓ : ℓ ∈ E) (hr : RegularLevel ℓ d)
    {P : JointOrbit L ℓ d t ≃ₜ Projectivization ℂ (V (Option (Fin n)))} {r : ℝ}
    (hred : JointReduction P r)
    (f : (Option (Fin n) → ℂ) → JointOrbit L ℓ d t) (x : Option (Fin n) → ℂ) :
    letI := transportAtlas (Option (Fin n) → ℂ) P
    ContMDiffAt 𝓘(ℝ,Option (Fin n) → ℂ) 𝓘(ℝ,Option (Fin n) → ℂ) ∞ f x ↔
      HasProjLift e hℓ f x :=
  (hred.lifting f x).trans (hasProjLift_iff e hcomp hℓ hr f x).symm

theorem projRepresents_iff (e : FibreComparison H D lam d E K t) (hcomp : ComparedFibre e)
    (hℓ : ℓ ∈ E) (hr : RegularLevel ℓ d)
    (P : JointOrbit L ℓ d t ≃ₜ Projectivization ℂ (V (Option (Fin n))))
    (Ω : ChartForms (Fin n)) :
    ProjRepresents e hℓ P Ω ↔ Represents P Ω := by
  constructor
  · intro hΩ p x hp i hi u v
    obtain ⟨hs,hq⟩ := (hcomp.fixed_plot hℓ hr p x).1 hp
    have hh := hΩ p x hs i hi u v
    dsimp only at hh
    rw [hq,liftForm_apply] at hh
    exact hh
  intro hΩ p x
  dsimp only
  intro hs i hi u v
  obtain ⟨z,_,hz,_,hj,hq⟩ := (hcomp.fixed_plot hℓ hr p x).2 hs
  have hh := hΩ z x hz i (by rwa [hj]) u v
  dsimp only at hh
  simp only [hj] at hh
  rw [hq,liftForm_apply]
  exact hh

theorem JointReduction.proj_iff (e : FibreComparison H D lam d E K t) (hcomp : ComparedFibre e)
    (hℓ : ℓ ∈ E) (hr : RegularLevel ℓ d)
    {P : JointOrbit L ℓ d t ≃ₜ Projectivization ℂ (V (Option (Fin n)))} {r : ℝ}
    (hred : JointReduction P r) (Ω : ChartForms (Fin n)) :
    ProjRepresents e hℓ P Ω ↔ Ω = fun i => r • fsChart i := by
  rw [projRepresents_iff e hcomp hℓ hr]
  exact ⟨hred.unique Ω,fun he => he.symm ▸ hred.pullback⟩

variable [Nonempty ι]

/-- The two forms determined after passing to the actual Proj fibres
have the same projective scale, including at the coordinate faces. -/
theorem projected_reductions
    (e₁ : FibreComparison H D lam d E K 1) (e₀ : FibreComparison H D lam d E K 0)
    (h₁ : ComparedFibre e₁) (h₀ : ComparedFibre e₀)
    (hL : Function.Injective L) (haxis : L (1,0) = c') (hc : ∀ i, c' i ≠ 0)
    (hℓ : ℓ ∈ E) (hr : RegularLevel ℓ d) :
    ∀ Ω : ChartForms (Fin n),
      (ProjRepresents e₁ hℓ (sourcePresentation hL hr haxis hc) Ω ↔
        Ω = fun i => ((d : ℝ) - realSlack ℓ) • fsChart i) ∧
      (ProjRepresents e₀ hℓ (centralPresentation hL hr haxis hc) Ω ↔
        Ω = fun i => ((d : ℝ) - realSlack ℓ) • fsChart i) :=
  fun Ω => ⟨(originalJointReduction hL hr haxis hc).proj_iff e₁ h₁ hℓ hr Ω,
    (centralJointReduction hL hr haxis hc).proj_iff e₀ h₀ hℓ hr Ω⟩

end Cutting.Degeneration.Transport

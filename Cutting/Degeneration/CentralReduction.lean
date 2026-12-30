module

public import Cutting.Degeneration.CentralForm
public import Cutting.Degeneration.HopfTransport

/-!
# The regular central-fibre reduction in Theorem 3.1

Start with the coordinates of the first reduction in Remark 3.2.
The remaining quotient is the orbit space of the diagonal circle. Its
smooth structure is characterised by the local lifting property. We give
the two-form on the full affine atlas, with the overlap law, and verify
the defining pullback identity of reduction on all tangent lifts.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

open Cutting.Hypertoric
open scoped Manifold
open Filter Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι] {ℓ : ι → ℝ} {c : ι → ℂ} {d : ℝ}
  (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0)

/-- A symplectic form given in the affine atlas of projective space. -/
structure ProjectiveSymplectic
    (Ω : Option κ → (κ → ℂ) → (κ → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (Ω i)
  closed : ∀ i, extDeriv (Ω i) = 0
  nondegenerate : ∀ i w u, (∀ v, Ω i w ![u, v] = 0) → u = 0
  overlap : ∀ i j w, (swapCoord j (chartLift i w)).1 ≠ 0 → ∀ u v,
    Ω j (chartTransition i j w)
      ![fderiv ℝ (chartTransition i j) w u, fderiv ℝ (chartTransition i j) w v] =
      Ω i w ![u, v]

theorem scaledFS_symplectic (κ : Type*) [Fintype κ] {r : ℝ} (hr : 0 < r) :
    ProjectiveSymplectic (κ := κ) (fun i => r • fsChart i) where
  smooth i := contDiff_const.smul (fsChart_smooth i)
  closed i := by
    funext w
    rw [extDeriv_smul, fsChart_closed, Pi.zero_apply, smul_zero]
  nondegenerate i w u hu := fsChart_nondegenerate i w u fun v =>
    (mul_eq_zero.mp (show r * fsChart i w ![u, v] = 0 from hu v)).resolve_left hr.ne'
  overlap i j w hi u v := congrArg (r * ·) (fsChart_overlap i j hi u v)

/-- Smoothness in the transported atlas is equivalent to the intrinsic
local lifting condition on the original orbit space. -/
theorem quotient_smooth_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → Orbit (centralLevel κ ℓ c d)) (x : E) :
    letI := transportAtlas (κ → ℂ) (centralHomeo κ h hc)
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ) ∞ f x ↔ HasLocalLift f x := by
  let _ := transportAtlas (κ → ℂ) (centralHomeo κ h hc)
  let e := transportDiffeomorph (κ → ℂ) (centralHomeo κ h hc)
  exact (e.contMDiffAt_diffeomorph_comp_iff (f := f) (x := x)
    (I' := 𝓘(ℝ, E)) le_rfl).symm.trans (central_smooth_iff h hc f x)

/-- The projective identification with the stated scale r. The quotient
is topological, the atlas has the smooth local lifting property, and the
pairing is inherited from the original central form on the level. -/
structure IsProjectiveReduction (κ : Type*) [Fintype κ] (h : RegularLevel ℓ d)
    (hc : ∀ i, c i ≠ 0) (r : ℝ) : Prop where
  positive : 0 < r
  smoothQuotient :
    letI := transportAtlas (κ → ℂ) (centralHomeo κ h hc)
    IsManifold 𝓘(ℝ, κ → ℂ) ∞ (Orbit (centralLevel κ ℓ c d)) ∧
      (∃ e : Diffeomorph 𝓘(ℝ, κ → ℂ) 𝓘(ℝ, κ → ℂ)
        (Orbit (centralLevel κ ℓ c d)) (Projectivization ℂ (V κ)) ∞,
        ∀ p, e p = centralHomeo κ h hc p) ∧
      (∀ (f : (κ → ℂ) → Orbit (centralLevel κ ℓ c d)) x,
        ContMDiffAt 𝓘(ℝ, κ → ℂ) 𝓘(ℝ, κ → ℂ) ∞ f x ↔ HasLocalLift f x)
  symplectic : ProjectiveSymplectic (κ := κ) (fun i => r • fsChart i)
  sections : ∀ i : Option κ, ContDiff ℝ ∞ (fun w => (centralLift h hc i w).val) ∧
    ∀ w, centralHomeo κ h hc (orbitMk (centralLift h hc i w)) = chartPoint i w
  chartForm : ∀ (i : Option κ) w,
    (productPlaneForm κ (centralPairForm ℓ c) (centralLift h hc i w).val).compContinuousLinearMap
      (fderiv ℝ (fun t => (centralLift h hc i t).val) w) = r • fsChart i w
  descent : ∀ (p : centralLevel κ ℓ c d) i,
    (swapCoord i (radialProduct κ h.2 hc p.val)).1 ≠ 0 → ∀ u v,
    fderiv ℝ (originalMoment κ ℓ c) p.val u = 0 →
    fderiv ℝ (originalMoment κ ℓ c) p.val v = 0 →
    productPlaneForm κ (centralPairForm ℓ c) p.val ![u, v] =
      r * fsChart i (projectCoord h hc i p.val)
        ![fderiv ℝ (projectCoord h hc i) p.val u, fderiv ℝ (projectCoord h hc i) p.val v]

/-- The regular central reduction is projective space with Fubini–Study
form multiplied by the cutting level minus the slack. -/
theorem centralReduction (κ : Type*) [Fintype κ] (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0) :
    IsProjectiveReduction κ h hc (d - realSlack ℓ) where
  positive := sub_pos.mpr h.1
  smoothQuotient :=
    ⟨transport_isManifold (κ → ℂ) (centralHomeo κ h hc),
      ⟨transportDiffeomorph (κ → ℂ) (centralHomeo κ h hc), fun _ => rfl⟩,
      quotient_smooth_iff h hc⟩
  symplectic := scaledFS_symplectic κ (sub_pos.mpr h.1)
  sections i := ⟨centralLift_smooth h hc i, centralLift_projects h hc i⟩
  chartForm := centralLift_pullback h hc
  descent := central_pairing h hc

end Cutting.Degeneration.Hopf

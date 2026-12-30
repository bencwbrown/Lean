module

public import Cutting.Degeneration.JointProjective
public import Cutting.Degeneration.DescendForm
public import Cutting.Degeneration.QuotientAtlas

/-!
# Symplectic descent of the gradient–Hamiltonian endpoint

The quotient at each end has its orbit topology and the smooth
structure tested by lifts to its own joint level. We use the central
projective coordinates also at the source. In these coordinates the
pullback of the target form has the same chart expressions. Equality
with the source form follows from the two level identities and the
existence of smooth chart sections on the source.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ} {c : ι → ℂ}

open scoped Manifold

/-- Local two-forms indexed by the homogeneous coordinates. -/
abbrev ChartForms (κ : Type*) [Fintype κ] :=
  Option (Option κ) → (Option κ → ℂ) → (Option κ → ℂ) [⋀^Fin 2]→L[ℝ] ℝ

/-- A projective description of the actual orbit space with its reduced
form. The lifting criterion tests smoothness in the quotient atlas. -/
structure JointReduction (P : JointOrbit L ℓ d s ≃ₜ Projectivization ℂ (V (Option κ)))
    (r : ℝ) : Prop where
  positive : 0 < r
  manifold :
    letI := transportAtlas (Option κ → ℂ) P
    IsManifold 𝓘(ℝ,Option κ → ℂ) ∞ (JointOrbit L ℓ d s)
  lifting : ∀ (f : (Option κ → ℂ) → JointOrbit L ℓ d s) x,
    letI := transportAtlas (Option κ → ℂ) P
    ContMDiffAt 𝓘(ℝ,Option κ → ℂ) 𝓘(ℝ,Option κ → ℂ) ∞ f x ↔ HasJointLift f x
  sections : HasChartSections P
  symplectic : ProjectiveSymplectic (κ := Option κ) (fun i => r • fsChart i)
  pullback : Represents P (fun i => r • fsChart i)
  unique : ∀ Ω : ChartForms κ, Represents P Ω → Ω = (fun i => r • fsChart i)

/-- The coordinate map at one is the coordinate map at zero composed
with the given orbit map. In this pair of atlases, identifying the
pulled-back two-form means equality of chart forms. -/
structure SymplecticDescent (e : JointOrbit L ℓ d 1 ≃ₜ JointOrbit L ℓ d 0)
    (P : JointOrbit L ℓ d 0 ≃ₜ Projectivization ℂ (V (Option κ))) (r : ℝ) : Prop where
  central : JointReduction P r
  source : JointReduction (e.trans P) r
  diffeomorphism :
    letI := transportAtlas (Option κ → ℂ) P
    letI := transportAtlas (Option κ → ℂ) (e.trans P)
    ∃ φ : Diffeomorph 𝓘(ℝ,Option κ → ℂ) 𝓘(ℝ,Option κ → ℂ)
      (JointOrbit L ℓ d 1) (JointOrbit L ℓ d 0) ∞, ∀ a, φ a = e a
  preserves : ∀ Ω₁ Ω₀ : ChartForms κ,
    Represents (e.trans P) Ω₁ → Represents P Ω₀ → Ω₁ = Ω₀

/-- The reduction argument is independent of the formula for the forms.
Test both on the same source lifts, then use a section in each chart. -/
theorem reduced_form_eq (hL : Function.Injective L) (h : RegularLevel ℓ d)
    {P : JointOrbit L ℓ d 0 ≃ₜ Projectivization ℂ (V (Option κ))} (hs : HasChartSections P)
    {Ω₁ Ω₀ : ChartForms κ}
    (h₁ : Represents ((reducedEndpoint hL h).trans P) Ω₁) (h₀ : Represents P Ω₀) :
    Ω₁ = Ω₀ :=
  h₁.unique (h₀.transport hL h) (hs.reverse hL h)

variable [Nonempty ι]
variable (hL : Function.Injective L) (h : RegularLevel ℓ d) (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Smoothness on the central quotient is detected by smooth local
lifts to the full original coordinates at zero. -/
theorem central_quotient_smooth_iff (f : E → JointOrbit L ℓ d 0) (x : E) :
    letI := transportAtlas (Option κ → ℂ) (centralPresentation hL h haxis hc)
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Option κ → ℂ) ∞ f x ↔ HasJointLift f x :=
  joint_smooth_iff _ f x (centralPresentation_smooth_iff hL h haxis hc f x)

/-- The source also has its own lifting criterion, using the level at one. -/
theorem source_quotient_smooth_iff (f : E → JointOrbit L ℓ d 1) (x : E) :
    letI := transportAtlas (Option κ → ℂ) (sourcePresentation hL h haxis hc)
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Option κ → ℂ) ∞ f x ↔ HasJointLift f x :=
  joint_smooth_iff _ f x (sourcePresentation_smooth_iff hL h haxis hc f x)

theorem centralJointReduction :
    JointReduction (centralPresentation hL h haxis hc) (d - realSlack ℓ) where
  positive := sub_pos.mpr h.1
  manifold := transport_isManifold (Option κ → ℂ) _
  lifting := central_quotient_smooth_iff hL h haxis hc
  sections := central_sections hL h haxis hc
  symplectic := scaledFS_symplectic _ (sub_pos.mpr h.1)
  pullback := central_represents hL h haxis hc
  unique _ hΩ := hΩ.unique (central_represents hL h haxis hc) (central_sections hL h haxis hc)

theorem originalJointReduction :
    JointReduction (sourcePresentation hL h haxis hc) (d - realSlack ℓ) where
  positive := sub_pos.mpr h.1
  manifold := transport_isManifold (Option κ → ℂ) _
  lifting := source_quotient_smooth_iff hL h haxis hc
  sections := source_sections hL h haxis hc
  symplectic := scaledFS_symplectic _ (sub_pos.mpr h.1)
  pullback := (central_represents hL h haxis hc).transport hL h
  unique _ hΩ := reduced_form_eq hL h (central_sections hL h haxis hc)
    hΩ (central_represents hL h haxis hc)

/-- Theorem 3.1, descent at a regular residual value. The quotient map
induced by the actual gradient–Hamiltonian endpoint is a diffeomorphism.
The two reduced forms agree under pullback and their common projective
scale is the cutting level minus the slack. -/
theorem regularReducedTransport :
    SymplecticDescent (reducedEndpoint hL h) (centralPresentation hL h haxis hc)
      (d - realSlack ℓ) where
  central := centralJointReduction hL h haxis hc
  source := originalJointReduction hL h haxis hc
  diffeomorphism := endpoint_diffeomorph hL h _
  preserves _ _ := reduced_form_eq hL h (central_sections hL h haxis hc)

end Cutting.Degeneration.Transport

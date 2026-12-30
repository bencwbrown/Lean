module

public import Cutting.Degeneration.SymplecticTransport
public import Cutting.Degeneration.RegularLocus

/-!
# Symplecticity of the regular gradient–Hamiltonian transport

We compare the existing homeomorphisms with smooth maps on ambient
neighbourhoods in both directions. Their derivatives invert one another
on family velocities. The pairing is preserved on all vertical velocities,
including those tangent to varying moment levels.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {t s r d : ℝ}

open Filter Topology

variable {S T : Set (Ambient ι κ)}

/-- Local smooth representatives of a specified homeomorphism and
its inverse. The pairing identity holds on the whole vertical tangent
space of the family, before imposing the real moment equations. -/
structure SymplecticLift (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (t : ℝ)
    (e : S ≃ₜ T) (a : S) (F G : Ambient ι κ → Ambient ι κ) : Prop where
  forward : SmoothTransportAt L ℓ t a.val F
  backward : SmoothTransportAt L ℓ (-t) (e a).val G
  agrees : ∀ᶠ x in 𝓝 a, F x.val = (e x).val
  inverse_agrees : ∀ᶠ y in 𝓝 (e a), G y.val = (e.symm y).val
  left : ∀ X, FamilyVelocity L a.val X →
    fderiv ℝ G (e a).val (fderiv ℝ F a.val X) = X
  right : ∀ Y, FamilyVelocity L (e a).val Y →
    fderiv ℝ F a.val (fderiv ℝ G (e a).val Y) = Y
  symplectic : ∀ X Y : Ambient ι κ, FamilyVelocity L a.val X → FamilyVelocity L a.val Y →
    X.1 = 0 → Y.1 = 0 →
    FamilyVelocity L (e a).val (fderiv ℝ F a.val X) ∧ (fderiv ℝ F a.val X).1 = 0 ∧
    flatForm ι κ ![fderiv ℝ F a.val X, fderiv ℝ F a.val Y] = flatForm ι κ ![X,Y]

/-- The sign choice need only realise the map locally. This allows
the balance itself to vary. -/
theorem symplecticLift_of_transport (hL : Function.Injective L) {e : S ≃ₜ T} {a : S}
    (ht : ∀ᶠ x in 𝓝 a, FieldTransport L ℓ t x.val (e x).val) :
    ∃ F G, SymplecticLift L ℓ t e a F G := by
  obtain ⟨F,he,hf⟩ := ht.self_of_nhds.smooth hL
  obtain ⟨G,he',hg⟩ := ht.self_of_nhds.reverse.smooth hL
  refine ⟨F,G,hf,hg,?_,?_,?_,?_,?_⟩
  · filter_upwards [ht, continuous_subtypeVal.continuousAt (x := a) |>.eventually hf.flow]
      with x hx hs
    exact (hs hx.reverse.target_patch).unique hL hx
  · have h : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by
      simpa only [ContinuousAt, Homeomorph.symm_apply_apply] using
        e.symm.continuous.continuousAt (x := e a)
    filter_upwards [h.eventually ht,
      continuous_subtypeVal.continuousAt (x := e a) |>.eventually hg.flow] with y hy hs
    rw [Homeomorph.apply_symm_apply] at hy
    exact (hs hy.target_patch).unique hL hy.reverse
  · intro X hX
    rw [← he]
    exact hf.reverse_deriv hL (he.symm ▸ hg) hX
  · intro Y hY
    rw [← he']
    exact hg.reverse_deriv hL (by rw [neg_neg, he']; exact hf) hY
  · intro X Y hX hY hx hy
    rw [← he]
    exact hf.symplectic hL hX hY hx hy

/-- On a full regular joint level the time s−r map is smooth in both
directions and preserves the vertical symplectic pairing. -/
theorem regularTransport_symplectic (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (a : levelAt L ℓ d s) :
    ∃ F G, SymplecticLift L ℓ (s-r) (regularTransportHomeomorph hL h hs hr) a F G :=
  symplecticLift_of_transport hL (Eventually.of_forall (moveLevel_spec hL h hs hr))

/-- The actual homeomorphism from the fibre at one to the central fibre. -/
theorem regularEndpoint_symplectic (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (a : levelAt L ℓ d 1) :
    ∃ F G, SymplecticLift L ℓ 1 (regularEndpoint hL h) a F G :=
  symplecticLift_of_transport hL (Eventually.of_forall (regularEndpoint_spec hL h))

/-- Including every central starting point, with no nonvanishing
assumptions on the surviving transverse or auxiliary coordinates. -/
theorem regularEndpoint_symm_symplectic (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (a : levelAt L ℓ d 0) :
    ∃ F G, SymplecticLift L ℓ (-1) (regularEndpoint hL h).symm a F G :=
  symplecticLift_of_transport hL (Eventually.of_forall (regularEndpoint_symm_spec hL h))

/-- The same conclusion holds across the union of regular levels,
with a single sign chart near each source point. -/
theorem regularLocus_symplectic (hL : Function.Injective L) (d : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (a : regularLocus L d s) :
    ∃ F G, SymplecticLift L (balance a.val) (s-r) (regularLocusHomeomorph hL d hs hr) a F G := by
  apply symplecticLift_of_transport hL
  filter_upwards [continuous_subtypeVal.continuousAt (x := a) |>.eventually
    (eventually_signs a.property.2.2)] with x hx
  exact fieldTransport_signs hx (moveRegular_spec hL d hs hr x).1

end Cutting.Degeneration.Transport

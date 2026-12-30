module

public import Cutting.Degeneration.CentralActionCut
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Effective phase rotations on the open orbit

The pair phases belonging to K act trivially on the whole cut.
After dividing out these phases, the stabiliser calculation gives
a free action on the open set. The group quotient map is open, so
passing to this quotient preserves joint continuity.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ}

abbrev EffectivePhases (K : Subgroup (ι → Circle)) (κ : Type*) :=
  ((ι → Circle) ⧸ K) × (Option κ → Circle)

variable (K : Subgroup (ι → Circle))

theorem effectiveTurn_rel (g : Option κ → Circle) (u : CutOrbit L A d 0 K)
    {r s : ι → Circle} (h : (r : (ι → Circle) ⧸ K) = s) :
    centralTurnOrbit K (r,g) u = centralTurnOrbit K (s,g) u := by
  have he : (r,g) * (r⁻¹ * s,1) = (s,g) := Prod.ext (mul_inv_cancel_left _ _) (mul_one _)
  rw [← he, centralTurnOrbit_mul,
    centralTurnOrbit_trivial K (r⁻¹ * s,1) (QuotientGroup.eq.mp h) rfl]

def effectiveTurn (θ : EffectivePhases K κ) (x : centralOpenOrbit L A d K) :
    centralOpenOrbit L A d K :=
  Quotient.liftOn θ.1
    (fun r => ⟨centralTurnOrbit K (r,θ.2) x.val, centralTurnOrbit_mem K _ x.property⟩)
    (fun _ _ h => Subtype.ext (effectiveTurn_rel K θ.2 x.val (Quotient.sound h)))

theorem effectiveTurn_mk (θ : CentralPhases ι κ) (x : centralOpenOrbit L A d K) :
    (effectiveTurn K (QuotientGroup.mk θ.1,θ.2) x).val = centralTurnOrbit K θ x.val := rfl

theorem effectiveTurn_one (x : centralOpenOrbit L A d K) : effectiveTurn K 1 x = x :=
  Subtype.ext (centralTurnOrbit_one K x.val)

theorem effectiveTurn_mul (θ φ : EffectivePhases K κ) (x : centralOpenOrbit L A d K) :
    effectiveTurn K (θ * φ) x = effectiveTurn K θ (effectiveTurn K φ x) := by
  obtain ⟨r,g⟩ := θ
  obtain ⟨s,h⟩ := φ
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective r
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective s
  exact Subtype.ext (centralTurnOrbit_mul K (a,g) (b,h) x.val)

theorem continuous_effectiveTurn :
    Continuous (fun z : EffectivePhases K κ × centralOpenOrbit L A d K =>
      effectiveTurn K z.1 z.2) := by
  have hq : IsOpenQuotientMap (fun z : CentralPhases ι κ × centralOpenOrbit L A d K =>
      (((QuotientGroup.mk z.1.1,z.1.2) : EffectivePhases K κ), z.2)) :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).prodMap IsOpenQuotientMap.id
  apply hq.continuous_comp_iff.mp
  apply continuous_induced_rng.mpr
  exact (continuous_centralTurnOrbit K).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

theorem effectiveTurn_free [Nonempty ι] (θ : EffectivePhases K κ)
    (x : centralOpenOrbit L A d K) : effectiveTurn K θ x = x ↔ θ = 1 := by
  obtain ⟨r,g⟩ := θ
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective r
  constructor
  · intro he
    obtain ⟨hr,hg⟩ := (centralTurnOrbit_free_on K (a,g) x.property).mp (congrArg Subtype.val he)
    exact Prod.ext ((QuotientGroup.eq_one_iff _).mpr hr) hg
  · intro he
    rw [he, effectiveTurn_one]

end Cutting.Degeneration.Transport

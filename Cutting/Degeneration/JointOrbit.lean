module

public import Cutting.Degeneration.TransportRotation
public import Cutting.Degeneration.TransportHomeomorph
public import Mathlib.Topology.Homeomorph.Quotient

/-!
# The joint orbit space and transport on the quotient

At a fixed residual level we divide out the independent pair phases
and the cutting circle. The latter rotates the products, U and y by
one common phase. Equivariance and injectivity upstairs identify the
two orbit relations, so the existing time map gives a homeomorphism
for the quotient topologies.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s t : ℝ}

omit [Fintype ι] in
theorem jointRotate_one (a : Ambient ι κ) :
    rotateAmbient κ (fun _ => 1) 1 1 a = a := by
  refine Prod.ext rfl (Prod.ext (funext fun i => one_mul _) (Prod.ext (funext fun i => ?_)
    (Prod.ext (one_smul ℂ _) (one_mul _))))
  change (1 : ℂ) / 1 * a.2.2.1 i = a.2.2.1 i
  rw [div_one, one_mul]

omit [Fintype ι] in
theorem jointRotate_mul (r r' : ι → ℂ) (γ δ : ℂ) (a : Ambient ι κ) :
    rotateAmbient κ (fun i => r' i * r i) (δ * γ) (δ * γ) a =
      rotateAmbient κ r' δ δ (rotateAmbient κ r γ γ a) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => mul_assoc _ _ _) (Prod.ext (funext fun i => ?_)
    (Prod.ext (mul_smul δ γ a.2.2.2.1) (mul_assoc _ _ _))))
  change (δ * γ) / (r' i * r i) * a.2.2.1 i = δ / r' i * (γ / r i * a.2.2.1 i)
  rw [← div_mul_div_comm, mul_assoc]

/-- The pair phases rotate z and act inversely on w. The common
cutting phase rotates w, U and y. -/
def jointSetoid (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (d s : ℝ) :
    Setoid (levelAt L ℓ d s) where
  r a b := ∃ (r : ι → ℂ) (γ : ℂ), (∀ i, Complex.normSq (r i) = 1) ∧
    Complex.normSq γ = 1 ∧ rotateAmbient κ r γ γ a.val = b.val
  iseqv := by
    constructor
    · exact fun a => ⟨fun _ => 1, 1, fun _ => map_one _, map_one _, jointRotate_one a.val⟩
    · rintro a b ⟨r,γ,hr,hγ,e⟩
      have hn {z : ℂ} (hz : Complex.normSq z = 1) : z ≠ 0 :=
        fun he => one_ne_zero (hz.symm.trans (Complex.normSq_eq_zero.mpr he))
      refine ⟨fun i => (r i)⁻¹, γ⁻¹, fun i => by rw [map_inv₀, hr, inv_one],
        by rw [map_inv₀, hγ, inv_one], ?_⟩
      rw [← e, ← jointRotate_mul, inv_mul_cancel₀ (hn hγ),
        show (fun i => (r i)⁻¹ * r i) = fun _ => 1 from
          funext fun i => inv_mul_cancel₀ (hn (hr i)), jointRotate_one]
    · rintro a b c ⟨r,γ,hr,hγ,e⟩ ⟨r',δ,hr',hδ,e'⟩
      exact ⟨fun i => r' i * r i, δ * γ, fun i => by rw [map_mul, hr', hr, one_mul],
        by rw [map_mul, hδ, hγ, one_mul], by rw [jointRotate_mul, e, e']⟩

/-- The quotient topology comes from the full joint level. -/
abbrev JointOrbit (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (d s : ℝ) :=
  Quotient (jointSetoid L ℓ d s)

def jointMk (a : levelAt L ℓ d s) : JointOrbit L ℓ d s := Quotient.mk _ a

theorem jointMk_eq (a b : levelAt L ℓ d s) :
    jointMk a = jointMk b ↔ ∃ (r : ι → ℂ) (γ : ℂ), (∀ i, Complex.normSq (r i) = 1) ∧
      Complex.normSq γ = 1 ∧ rotateAmbient κ r γ γ a.val = b.val :=
  Quotient.eq

theorem jointMk_isQuotientMap :
    Topology.IsQuotientMap (jointMk (L := L) (ℓ := ℓ) (d := d) (s := s)) :=
  isQuotientMap_quotient_mk'

theorem continuous_jointMk :
    Continuous (jointMk (L := L) (ℓ := ℓ) (d := d) (s := s)) :=
  jointMk_isQuotientMap.continuous

theorem jointMk_surjective :
    Function.Surjective (jointMk (L := L) (ℓ := ℓ) (d := d) (s := s)) :=
  jointMk_isQuotientMap.surjective

theorem transport_orbit_iff (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (a b : levelAt L ℓ d s) :
    jointSetoid L ℓ d s a b ↔ jointSetoid L ℓ d t
      (regularTransportHomeomorph hL h hs ht a) (regularTransportHomeomorph hL h hs ht b) := by
  constructor
  · rintro ⟨r,γ,hr,hγ,e⟩
    have ha : rotateLevel hr hγ hγ a = b := Subtype.ext e
    refine ⟨r,γ,hr,hγ,?_⟩
    exact congrArg Subtype.val ((regularTransport_rotate hL h hs ht hr hγ hγ a).symm.trans
      (congrArg (regularTransport hL h hs ht) ha))
  · rintro ⟨r,γ,hr,hγ,e⟩
    refine ⟨r,γ,hr,hγ,?_⟩
    have ha : rotateLevel hr hγ hγ a = b := (regularTransport hL h hs ht).injective
      ((regularTransport_rotate hL h hs ht hr hγ hγ a).trans (Subtype.ext e))
    exact congrArg Subtype.val ha

/-- Descend the time-one map to the two regular orbit spaces. -/
def reducedEndpoint (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    JointOrbit L ℓ d 1 ≃ₜ JointOrbit L ℓ d 0 :=
  Homeomorph.Quotient.congr (rX := jointSetoid L ℓ d 1) (rY := jointSetoid L ℓ d 0)
    (regularEndpoint hL h) (transport_orbit_iff hL h ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩)

theorem reducedEndpoint_mk (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (a : levelAt L ℓ d 1) :
    reducedEndpoint hL h (jointMk a) = jointMk (regularEndpoint hL h a) := rfl

theorem reducedEndpoint_symm_mk (hL : Function.Injective L) (h : RegularLevel ℓ d)
    (a : levelAt L ℓ d 0) :
    (reducedEndpoint hL h).symm (jointMk a) = jointMk ((regularEndpoint hL h).symm a) := rfl

end Cutting.Degeneration.Transport

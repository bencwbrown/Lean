module

public import Cutting.Degeneration.ChartQuotient

/-!
# Ratios of forms of the same degree on Proj

Write a/b on any open contained in D₊(b). We use the structure sheaf
itself so that specialisation acts by the scheme map on sections.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace Cutting.Degeneration.Twist

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {N : ℕ}
  {U V : (Proj 𝒜).Opens}

set_option backward.isDefEq.respectTransparency false

/-- The regular function a/b, with no condition on zeros of a. -/
def ratio (a b : 𝒜 N) (hb : U ≤ Proj.basicOpen 𝒜 b.val) : Γ(Proj 𝒜, U) :=
  ⟨fun x => HomogeneousLocalization.mk ⟨N, a, b, hb x.property⟩,
    fun x => ⟨U, x.property, 𝟙 _, N, a, b, _, fun _ => rfl⟩⟩

theorem ratio_res (a b : 𝒜 N) (hb : U ≤ Proj.basicOpen 𝒜 b.val) (h : V ≤ U) :
    (Proj 𝒜).presheaf.map (homOfLE h).op (ratio a b hb) = ratio a b (h.trans hb) := rfl

theorem ratio_self (a : 𝒜 N) (ha : U ≤ Proj.basicOpen 𝒜 a.val) :
    ratio a a ha = 1 := by
  refine Subtype.ext (funext fun x => val_injective _ ?_)
  erw [Proj.one_apply, val_one]
  change Localization.mk a.val (⟨a.val, ha x.property⟩ :
    x.val.asHomogeneousIdeal.toIdeal.primeCompl) = 1
  rw [Localization.mk_eq_mk', IsLocalization.mk'_self]

theorem ratio_mul (a b c : 𝒜 N) (hb : U ≤ Proj.basicOpen 𝒜 b.val)
    (hc : U ≤ Proj.basicOpen 𝒜 c.val) :
    ratio a b hb * ratio b c hc = ratio a c hc := by
  refine Subtype.ext (funext fun x => val_injective _ ?_)
  erw [Proj.mul_apply, val_mul]
  change Localization.mk a.val (⟨b.val, hb x.property⟩ :
    x.val.asHomogeneousIdeal.toIdeal.primeCompl) *
    Localization.mk b.val ⟨c.val, hc x.property⟩ = Localization.mk a.val ⟨c.val, hc x.property⟩
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, one_mul]
  ring

/-- Transition functions are units, including over nonreduced base rings. -/
def transition (a b : 𝒜 N) (ha : U ≤ Proj.basicOpen 𝒜 a.val)
    (hb : U ≤ Proj.basicOpen 𝒜 b.val) : Γ(Proj 𝒜, U)ˣ where
  val := ratio a b hb
  inv := ratio b a ha
  val_inv := (ratio_mul a b a hb ha).trans (ratio_self a ha)
  inv_val := (ratio_mul b a b ha hb).trans (ratio_self b hb)

def power (a : 𝒜 N) (m : ℕ) : 𝒜 (m * N) :=
  ⟨a.val ^ m, SetLike.pow_mem_graded m a.property⟩

theorem power_open (a : 𝒜 N) {m : ℕ} (hm : 0 < m) :
    Proj.basicOpen 𝒜 (power a m).val = Proj.basicOpen 𝒜 a.val :=
  Proj.basicOpen_pow 𝒜 _ m hm

theorem ratio_pow (a b : 𝒜 N) (hb : U ≤ Proj.basicOpen 𝒜 b.val) (m : ℕ)
    (h : U ≤ Proj.basicOpen 𝒜 (power b m).val) :
    ratio (power a m) (power b m) h = ratio a b hb ^ m := by
  refine Subtype.ext (funext fun x => val_injective _ ?_)
  erw [Proj.pow_apply, val_pow]
  change Localization.mk (a.val ^ m) (⟨b.val ^ m, h x.property⟩ :
    x.val.asHomogeneousIdeal.toIdeal.primeCompl) =
    Localization.mk a.val ⟨b.val, hb x.property⟩ ^ m
  rw [Localization.mk_pow]
  rfl

variable {S B : Type} [CommRing S] [CommRing B] [Algebra S B]
  {ℬ : ℕ → Submodule S B} [GradedAlgebra ℬ] (g : 𝒜 →+*ᵍ ℬ)
  (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)

theorem ratio_pullback (a b : 𝒜 N) (hb : U ≤ Proj.basicOpen 𝒜 b.val) :
    (Proj.map g hg).app U (ratio a b hb) =
      ratio (g.gradedAddHom N a) (g.gradedAddHom N b)
        (show Proj.map g hg ⁻¹ᵁ U ≤ Proj.basicOpen ℬ (g b.val) from
          fun _ hx => hb hx) := by
  refine Subtype.ext (funext fun p => ?_)
  change HomogeneousLocalization.mk _ = .mk _
  ext
  simp

end Cutting.Degeneration.Twist

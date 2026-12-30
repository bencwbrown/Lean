module

public import Cutting.Hypertoric.ProductSections
public import Cutting.Hypertoric.InvariantPolynomial

/-!
# Fixed sections of the cutting action (Part II, Lemma 5.5)

On the product, pullback rotates the base, sends y to c y and acts on
the frame by c^(-h). We impose the fixed-point condition on genuine regular
sections before identifying its effect on their polynomial coefficients.
Here h is d for the line itself and md in tensor power m.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial

variable {ι K Y ρ : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "J" => momentIdeal g
local notation "U" => semistableOpen (momentIdeal g) iota lam
local notation "B" => Regular (semistableOpen (momentIdeal g) iota lam)
local notation "T" => Regular (cylinder (semistableOpen (momentIdeal g) iota lam))
local notation "rot" => fun c => AlgHom.toLinearMap (rotationOpenPull iota lam g c)
local notation "extY" => polynomialSection (momentIdeal g) iota lam

/-- Pullback on regular functions by the diagonal cutting action. -/
def diagonalPull (c : Kˣ) : T →ₐ[K] T :=
  productPull J iota lam (rotationPull g c)
    (fun ℓ => ⟨c ^ slack ℓ, by simpa using rotationPull_chartMonomial g c ℓ⟩) c

/-- Sections carry the inverse of the character on the fibre. -/
def cuttingPull (h : ℕ) (c : Kˣ) : Module.End K T :=
  ((c : K) ^ (-(h : ℤ))) • (diagonalPull g iota lam c).toLinearMap

/-- The cutting-invariant part of the product sections. -/
def invariantSections (m h : ℕ) : Submodule K T where
  carrier := {s | s ∈ productSections J iota lam m ∧
    ∀ c : Kˣ, cuttingPull g iota lam h c s = s}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ => map_zero _⟩
  add_mem' := fun hx hy => ⟨Submodule.add_mem _ hx.1 hy.1, fun c => by
    rw [map_add, hx.2 c, hy.2 c]⟩
  smul_mem' := fun a _ hx => ⟨Submodule.smul_mem _ a hx.1, fun c => by
    rw [map_smul, hx.2 c]⟩

theorem diagonalPull_polynomial (c : Kˣ) (p : (B)[X]) :
    diagonalPull g iota lam c (extY p) =
      extY (linePull (rotationOpenPull iota lam g c).toRingHom (algebraMap K B c) p) :=
  productPull_polynomialSection J iota lam (rotationPull g c)
    (fun ℓ => ⟨c ^ slack ℓ, by simpa using rotationPull_chartMonomial g c ℓ⟩) c p

/-- The factor c^j from y^j and c^(-h) from the frame leave weight h − j
for the corresponding coefficient. -/
private theorem cut_scalar_iff {M : Type*} [AddCommGroup M] [Module K M]
    (h j : ℕ) (c : Kˣ) (a x : M) :
    ((c : K) ^ (-(h : ℤ))) • ((c : K) ^ j • a) = x ↔
      a = ((c : K) ^ ((h : ℤ) - j)) • x := by
  rw [← zpow_natCast, ← mul_smul, ← zpow_add₀ c.ne_zero,
    show -(h : ℤ) + j = -((h : ℤ) - j) by omega, zpow_neg,
    inv_smul_eq_iff₀ (zpow_ne_zero _ c.ne_zero)]

variable [(extendedIdeal (momentIdeal g)).IsPrime]

theorem cuttingPull_fixed_iff (h : ℕ) (c : Kˣ) (p : (B)[X]) :
    cuttingPull g iota lam h c (extY p) = extY p ↔
      ∀ j : ℕ, rotationOpenPull iota lam g c (p.coeff j) =
        ((c : K) ^ ((h : ℤ) - j)) • p.coeff j := by
  change ((c : K) ^ (-(h : ℤ))) • diagonalPull g iota lam c (extY p) = _ ↔ _
  rw [diagonalPull_polynomial, ← map_smul (extY), (polynomialSection_injective J iota lam).eq_iff]
  constructor
  · intro he j
    have hj := congrArg (fun q : (B)[X] => q.coeff j) he
    rwa [AddMonoidAlgebra.coeff_smul_apply, linePull_coeff_smul, cut_scalar_iff] at hj
  · intro he
    ext j
    rw [AddMonoidAlgebra.coeff_smul_apply, linePull_coeff_smul, cut_scalar_iff]
    exact he j

/-- Precisely the coefficients of weights h − j occur at y^j. -/
theorem invariantSections_iff (m h : ℕ) (p : (B)[X]) :
    extY p ∈ invariantSections g iota lam m h ↔
      p ∈ invariantPoly (descentSections J iota lam m) (rot) h := by
  constructor
  · rintro ⟨hs, hc⟩ j
    exact ⟨(mem_productSections_iff J iota lam m p).mp hs j,
      fun c => (cuttingPull_fixed_iff g iota lam h c p).mp (hc c) j⟩
  · intro hp
    exact ⟨(mem_productSections_iff J iota lam m p).mpr (fun j => (hp j).1),
      fun c => (cuttingPull_fixed_iff g iota lam h c p).mpr (fun j => (hp j).2 c)⟩

variable [Infinite K]

/-- The coefficient description and the geometric fixed space are isomorphic. -/
def invariantSectionEquiv (m h : ℕ) :
    invariantPoly (descentSections J iota lam m) (rot) h ≃ₗ[K]
      invariantSections g iota lam m h :=
  (Submodule.equivMapOfInjective (extY).toLinearMap (polynomialSection_injective J iota lam) _).trans
    (LinearEquiv.ofEq _ _ (by
      ext s
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact (invariantSections_iff g iota lam m h p).mpr hp
      · intro hs
        obtain ⟨p, rfl⟩ := polynomialSection_surjective J iota lam s
        exact ⟨p, (invariantSections_iff g iota lam m h p).mp hs, rfl⟩))

theorem invariantSectionEquiv_apply (m h : ℕ)
    (p : invariantPoly (descentSections J iota lam m) (rot) h) :
    (invariantSectionEquiv g iota lam m h p).val = extY p.val := rfl

end Cutting.Hypertoric

module

public import Cutting.Hypertoric.CutComparison

/-!
# Residual equivariance of homogenisation

The auxiliary coordinate carries no residual weight. We use the twisted
pullback by an ambient lift t, then prove that the result on product sections
only depends on the restriction of t to the residual character lattice.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial Multiplicative

section Product

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "B" => Regular (semistableOpen J iota lam)
local notation "T" => Regular (cylinder (semistableOpen J iota lam))
variable (m : ℕ) (t : Multiplicative (ι → ℤ) →* Kˣ)

/-- The base acts on the first factor, with the inverse fibre character. -/
def ambientProductPull : Module.End K T :=
  (t (ofAdd (-(m • lam))) : K) •
    (productPull J iota lam (torusPull J (AddMonoidHom.id _) t)
      (fun ℓ => ⟨_, torusPull_chart J (AddMonoidHom.id _) t ℓ⟩) 1).toLinearMap

/-- The corresponding operation on polynomials fixes y. -/
def ambientPolynomial (p : (B)[X]) : (B)[X] :=
  (t (ofAdd (-(m • lam))) : K) •
    linePull (openPull J iota lam (torusPull J (AddMonoidHom.id _) t)
      (fun ℓ => ⟨_, torusPull_chart J (AddMonoidHom.id _) t ℓ⟩)).toRingHom
      (algebraMap K B 1) p

theorem ambientPolynomial_coeff (p : (B)[X]) (j : ℕ) :
    (ambientPolynomial J iota lam m t p).coeff j =
      ambientOpenPull J iota lam m t (p.coeff j) := by
  rw [ambientPolynomial, AddMonoidAlgebra.coeff_smul_apply, linePull_coeff_smul, one_pow, one_smul]
  rfl

theorem ambientProductPull_polynomial (p : (B)[X]) :
    ambientProductPull J iota lam m t (polynomialSection J iota lam p) =
      polynomialSection J iota lam (ambientPolynomial J iota lam m t p) := by
  rw [ambientPolynomial, map_smul]
  exact congrArg (fun x : T => (t (ofAdd (-(m • lam))) : K) • x)
    (productPull_polynomialSection J iota lam (torusPull J (AddMonoidHom.id _) t)
      (fun ℓ => ⟨_, torusPull_chart J (AddMonoidHom.id _) t ℓ⟩) 1 p)

variable [Infinite K] [(extendedIdeal J).IsPrime]

/-- Different ambient lifts of one residual point give the same action. -/
theorem ambientProductPull_congr (u : Multiplicative (ι → ℤ) →* Kˣ)
    (hsep : SeparatesWeights K Y) (htu : ∀ ℓ ∈ iota.ker, t (ofAdd ℓ) = u (ofAdd ℓ))
    {s : T} (hs : s ∈ productSections J iota lam m) :
    ambientProductPull J iota lam m t s = ambientProductPull J iota lam m u s := by
  obtain ⟨p, rfl⟩ := polynomialSection_surjective J iota lam s
  rw [ambientProductPull_polynomial, ambientProductPull_polynomial]
  apply congrArg
  ext j
  rw [ambientPolynomial_coeff, ambientPolynomial_coeff]
  exact ambientOpenPull_congr J iota lam m t u hsep htu
    ((mem_productSections_iff J iota lam m p).mp hs j)

end Product

section Comparison

variable {ι K Y ρ : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "J" => momentIdeal g
local notation "B" => Regular (semistableOpen (momentIdeal g) iota lam)
local notation "rot" => fun c => AlgHom.toLinearMap (rotationOpenPull iota lam g c)

variable [(extendedIdeal (momentIdeal g)).IsPrime]
  (hsep : SeparatesWeights K Y) (m h : ℕ) (t : Multiplicative (ι → ℤ) →* Kˣ)

include hsep in
theorem ambientOpenPull_preserves_weight (i : ℤ) (x : B)
    (hx : x ∈ rotationSpace (descentSections J iota lam m) (rot) i) :
    ambientOpenPull J iota lam m t x ∈ rotationSpace (descentSections J iota lam m) (rot) i := by
  refine ⟨ambientOpenPull_mem J iota lam m t hsep hx.1, fun c => ?_⟩
  have he : rotationOpenPull iota lam g c x = (c : K) ^ i • x := hx.2 c
  change rotationOpenPull iota lam g c (ambientOpenPull J iota lam m t x) = _
  rw [← map_smul (ambientOpenPull J iota lam m t), ← he]
  obtain ⟨a, ⟨_, rfl⟩, _⟩ := extend_section J iota lam hsep m hx.1
  rw [ambientOpenPull_restrict, rotationOpenPull_restrict, rotationOpenPull_restrict,
    ambientOpenPull_restrict, ambientPull_apply, ambientPull_apply, map_smul,
    rotationPull_torusPull]

include hsep in
theorem ambientOpenPull_filtered {x : B} (hx : x ∈ filteredSections g iota lam m h) :
    ambientOpenPull J iota lam m t x ∈ filteredSections g iota lam m h :=
  cutFiltration_map_mem _ _ _ _ (ambientOpenPull_preserves_weight g iota lam hsep m t) hx

variable [CharZero K]

include hsep in
/-- Homogenisation commutes with the twisted pullback of the residual torus. -/
theorem cutSectionEquiv_ambient (x : filteredSections g iota lam m h) :
    (cutSectionEquiv g iota lam m h ⟨ambientOpenPull J iota lam m t x,
        ambientOpenPull_filtered g iota lam hsep m h t x.property⟩).val =
      ambientProductPull J iota lam m t (cutSectionEquiv g iota lam m h x).val := by
  rw [cutSectionEquiv_apply, cutSectionEquiv_apply, ambientProductPull_polynomial]
  apply congrArg
  ext j
  rw [ambientPolynomial_coeff]
  exact invariantPolyEquiv_natural _ _ _ _ (ambientOpenPull_preserves_weight g iota lam hsep m t)
    x _ rfl j

end Comparison

end Cutting.Hypertoric

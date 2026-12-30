module

public import Cutting.Degeneration.ConeOpenOrbit
public import Cutting.Degeneration.ConeActionPoints
public import Cutting.Degeneration.ActionTransport
public import Cutting.Degeneration.ActionDiagrams
public import Cutting.Degeneration.TorusLattice
public import Cutting.Degeneration.Theorem21Family

/-!
# The algebraic torus action on the central scheme fibre

Transport the action through the isomorphism from the pullback at zero
to Proj of the cone algebra. The action itself is independent of the
strict monomial used to exhibit its dense open orbit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

/-- The normal toric conclusion for a projective scheme over a field.
The lattice is finite free. The action includes the open immersion and
the equation on the fibre product of two copies of the torus. -/
def NormalToricOver {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) (Λ : Type) [AddCommGroup Λ] : Prop :=
  AlgebraicGeometry.IsIntegral X ∧ NormalStalks X ∧
    (∃ k : ℕ, Nonempty (Λ ≃+ (Fin k → ℤ))) ∧ Nonempty (DenseTorusAction π Λ)

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [Field K] {r : ℕ}
  (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

local notation "Λ" => torusLattice M (r+1)
set_option maxHeartbeats 700000

/-- The operation on the actual categorical fibre over zero. -/
def centralOperation (hL : Function.Injective L) :
    TorusOperation (fibreToBase A L lam d 0) Λ :=
  TorusOperation.ofIso (centralFibreIso A L lam d hL)
    (centralFibreIso_over A L lam d hL) (coneOperation K L lam d (r+1))

/-- The morphism T ×ₖ Y₀ → Y₀. No choice of open chart is involved. -/
def centralTorusAction (hL : Function.Injective L) :
    pullback (torusBase K Λ) (fibreToBase A L lam d 0) ⟶ schemeFibre A L lam d 0 :=
  (centralOperation A L lam d hL).act

variable (hL : Function.Injective L)

@[reassoc]
theorem centralTorusAction_over :
    centralTorusAction A L lam d hL ≫ fibreToBase A L lam d 0 =
      pullback.snd (torusBase K Λ) (fibreToBase A L lam d 0) ≫ fibreToBase A L lam d 0 :=
  (centralOperation A L lam d hL).over

theorem centralTorusAction_identity : (centralOperation A L lam d hL).Identity :=
  TorusOperation.ofIso_identity (centralFibreIso A L lam d hL)
    (centralFibreIso_over A L lam d hL) _ (coneOperation_identity K L lam d (r+1))

theorem centralTorusAction_assoc : (centralOperation A L lam d hL).Associative :=
  TorusOperation.ofIso_assoc (centralFibreIso A L lam d hL)
    (centralFibreIso_over A L lam d hL) _ (coneOperation_assoc K L lam d (r+1))

/-- The action, its laws and the dense open immersion indexed by p. -/
def centralDenseTorusAction (hL : Function.Injective L) (p : labelCone L lam d (r+1))
    (hp : StrictLabel L lam d (r+1) p) :
    DenseTorusAction (fibreToBase A L lam d 0) Λ :=
  DenseTorusAction.ofIso (centralFibreIso A L lam d hL)
    (centralFibreIso_over A L lam d hL) (coneDenseAction K L lam d (r+1) hL p hp)

theorem centralDenseTorusAction_act (p : labelCone L lam d (r+1))
    (hp : StrictLabel L lam d (r+1) p) :
    (centralDenseTorusAction A L lam d hL p hp).act = centralTorusAction A L lam d hL := rfl

/-- The open torus acts by multiplication on itself, on T ×ₖ T. -/
theorem centralTorusAction_extends (p : labelCone L lam d (r+1))
    (hp : StrictLabel L lam d (r+1) p) :
    let a := centralDenseTorusAction A L lam d hL p hp
    (centralOperation A L lam d hL).Extends a.ι a.ι_over :=
  (centralDenseTorusAction A L lam d hL p hp).equivariant

include hL in
/-- The actual central fibre is integral and normal, and has a split torus
acting with the torus itself as a dense open orbit. -/
theorem centralFibre_normalToric (hd : 0 < d) (T : Finset M) (c : M → ℝ)
    (h : ∀ i, 0 ≤ (lam i : ℝ) + ∑ x ∈ T, c x * (L x i : ℝ)) :
    NormalToricOver (fibreToBase A L lam d 0) Λ := by
  obtain ⟨p, hp⟩ := strictLabel_exists L lam d (r+1) hd T c h
  have hi := (torusι_spec K L lam d (r+1) hL p hp).1
  exact ⟨AlgebraicGeometry.IsIntegral.of_isIso (centralFibreIso A L lam d hL).inv,
    centralFibre_normal A L lam d hL, torusLattice_free L (r+1) hL,
    ⟨centralDenseTorusAction A L lam d hL p hp⟩⟩

end Cutting.Degeneration

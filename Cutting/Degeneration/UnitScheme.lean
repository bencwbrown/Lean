module

public import Cutting.Degeneration.RayProjExtension
public import Cutting.Degeneration.ProductComparison
public import Cutting.Degeneration.UnitBaseChange
public import Cutting.Degeneration.Theorem21Proj

/-!
# A product of schemes when the parameter is a unit

The two flat extensions of scalars give two pullback squares. We compare
their sources by rescaling the transverse variables over the same ground
ring. The resulting isomorphism is over the entire new base.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {ι M K : Type} [Fintype ι] [AddCommGroup M] [Field K]
  (S : Type) [CommRing S] [Algebra K S] [Algebra (Polynomial K) S]
  [IsScalarTower K (Polynomial K) S] [Module.Flat (Polynomial K) S]
  {r : ℕ} (A : ι → Fin r → K) (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)

set_option maxHeartbeats 800000 in
/-- Over a flat K[τ]-algebra in which τ is invertible, identify the
restricted family with the pullback of the scheme fibre at one. -/
def unitSchemeProduct (hL : Function.Injective L)
    (hu : IsUnit (algebraMap (Polynomial K) S Polynomial.X)) :
    {e : pullback (projFamily A L lam d)
          (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) S))) ≅
        pullback (fibreToBase A L lam d 1) (Spec.map (CommRingCat.ofHom (algebraMap K S))) //
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _} := by
  let B := fun i j => algebraMap K S (A i j)
  let p := rayProjSquare (F := family A) (G := axis B (hu.unit : S))
    (by intro i; rw [map_family_algebraMap, hu.unit_spec])
    L lam d (axis_linear _ _) (axis_linear B _) hL
  let q := rayProjSquare (F := axis A 1) (G := axis B 1)
    (by intro i; rw [map_axis, map_one])
    L lam d (axis_linear A 1) (axis_linear B 1) hL
  let i := unitProjOver B hu.unit L lam d
  exact productComparison p.property q.property (fibre_isPullback A L lam d hL 1)
    i.val i.property

end Cutting.Degeneration

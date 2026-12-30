module

public import Cutting.Degeneration.ProjExtension
public import Cutting.Degeneration.RayExtension

/-!
# Changing the coefficient ring of the projective ray

The ray basis identifies extension of ground coefficients with a tensor
product. The graded comparison on Proj now gives the scheme pullback
for any flat extension of the coefficient ring.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration

variable {ι M R S : Type} [Fintype ι] [AddCommGroup M] [CommRing R] [CommRing S]
  [Algebra R S] [Module.Flat R S] {n : ℕ} {F : ι → Coeff R n} {G : ι → Coeff S n}
  (hf : ∀ i, MvPolynomial.map (algebraMap R S) (F i) = G i)
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ)
  (hF : ∀ i, (F i).IsHomogeneous 1) (hG : ∀ i, (G i).IsHomogeneous 1)

set_option maxHeartbeats 500000 in
/-- A cartesian square with the map on Proj induced by the extension of coefficients. -/
def rayProjSquare (hL : Function.Injective L) :=
  @subProjExtension R S _ _ _ _ (Tagged F) (Tagged G) _ _ _ _
    (ray F L lam d hF) (ray G L lam d hG)
    (rayGrade F L lam d hF) (rayGrade G L lam d hG)
    (rayGradedAlgebra F L lam d hF) (rayGradedAlgebra G L lam d hG)
    (rayExtension hf L lam d hF hG) (rayBaseChange hf L lam d hF hG hL)
    (rayExtension_tmul hf L lam d hF hG hL) (rayExtension_scalar hf L lam d hF hG)

end Cutting.Degeneration

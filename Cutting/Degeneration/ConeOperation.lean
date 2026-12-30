module

public import Cutting.Degeneration.ConeDiagonal
public import Cutting.Degeneration.SchemeAction

/-!
# The action morphism on the projective spectrum of the cone

The pullback T × X is Proj K[Λ][C]. On this model we first apply
the automorphism given by the universal character and then project
to X. We compute its value after any change of the parameter ring.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cutting.Degeneration

variable {ι M : Type} [AddCommGroup M] (K : Type) [Field K] (L : M →+ (ι → ℤ))
  (lam : ι → ℤ) (d n : ℕ)

local notation "Λ" => torusLattice M n
local notation "D" => AddMonoidAlgebra K Λ

/-- The action T × X → X, with X the projective cone model. -/
def coneOperation : TorusOperation (coneBase L lam d n K) Λ where
  act :=
    (coneProjMap_isPullback L lam d n (algebraMap K D)).flip.isoPullback.inv ≫
    (torusAut D L lam d n (universalChar K Λ)).hom ≫ coneProjMap L lam d n (algebraMap K D)
  over := by
    unfold coneBase
    rw [Category.assoc, Category.assoc, coneProjMap_over, ← Category.assoc
      (torusAut D L lam d n (universalChar K Λ)).hom, torusAut_over,
      ← coneProjMap_over, IsPullback.isoPullback_inv_snd_assoc]

variable {K} {W : Scheme.{0}}

/-- An arbitrary parameter point T(R) evaluates the universal automorphism.
The test scheme W need not be affine and the map K[Λ] → R need not be flat. -/
theorem coneOperation_eval {R : Type} [CommRing R] (k : K →+* R)
    (q : AddMonoidAlgebra K Λ →+* R) (hq : q.comp (algebraMap K D) = k)
    (t : W ⟶ splitTorus K Λ) (x : W ⟶ coneModel L lam d n K)
    (h : t ≫ torusBase K Λ = x ≫ coneBase L lam d n K)
    (z : W ⟶ coneModel L lam d n R)
    (ht : z ≫ coneBase L lam d n R ≫ Spec.map (CommRingCat.ofHom q) = t)
    (hx : z ≫ coneProjMap L lam d n k = x) :
    (coneOperation K L lam d n).onPoint t x h =
      z ≫ (torusAut R L lam d n (evalChar q)).hom ≫ coneProjMap L lam d n k := by
  let c := (coneProjMap_isPullback L lam d n (algebraMap K D)).flip
  have hcomp : coneProjMap L lam d n q ≫ coneProjMap L lam d n (algebraMap K D) =
      coneProjMap L lam d n k := by rw [← coneProjMap_comp, hq]
  have hl : pullback.lift t x h ≫ c.isoPullback.inv = z ≫ coneProjMap L lam d n q := by
    apply c.hom_ext
    · rw [Category.assoc, c.isoPullback_inv_fst, pullback.lift_fst, Category.assoc,
        coneProjMap_over]
      exact ht.symm
    · rw [Category.assoc, c.isoPullback_inv_snd, pullback.lift_snd, Category.assoc, hcomp, hx]
  change pullback.lift t x h ≫ c.isoPullback.inv ≫
    (torusAut D L lam d n (universalChar K Λ)).hom ≫ coneProjMap L lam d n (algebraMap K D) = _
  rw [← Category.assoc, hl, Category.assoc,
    torusAut_change_assoc L lam d n q (universalChar K Λ) (evalChar q) (fun _ => rfl), hcomp]

end Cutting.Degeneration

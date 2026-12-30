module

public import Cutting.Degeneration.OrbitDifferential
public import Cutting.Degeneration.OriginalResidual
public import Cutting.Degeneration.GenericAxis
public import Cutting.Degeneration.PartIIData
public import Cutting.Degeneration.ArrangementRank
public import Cutting.Degeneration.ResidualRegular
public import Cutting.Degeneration.FamilyStabiliser

/-!
# The regularity hypotheses of Part II

There are three tests. The first concerns the uncut hyperkähler moment
map, the second the rotation on its quotient, and the third the residual
map after cutting. The last test concerns values in the image. The same
set of labels works for all members of the family.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι σ : Type} [Fintype ι] [Fintype σ] {n : ℕ}
  {W : σ → ι → ℤ} {lam : ι → ℤ} {d : ℝ}
  {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}

/-- The dual-valued hyperkähler moment map has regular value (ν,0)
exactly for a simple real arrangement. -/
theorem hyperDualRegular_iff_simple :
    HyperDualRegular U lam ↔ ∀ x : σ → ℝ, LinearIndependent ℝ
      (fun i : {i // U x i + (lam i : ℝ) = 0} => (LinearMap.proj i.val).comp U) :=
  hyperDualRegular_iff.trans hyperRegular_iff_simple

omit [Fintype σ] in
theorem HyperDualRegular.cut_iff (h : HyperDualRegular U lam) :
    RotationQuotientRegular U lam d ↔ CombinedCutRegular U lam d :=
  rotationQuotientRegular_iff.trans (combinedCutRegular_iff (hyperDualRegular_iff.mp h)).symm

theorem HyperDualRegular.wallRank (h : HyperDualRegular U lam)
    {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} (e : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n))
    (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (U v i : ℂ)) (d : ℝ) :
    WallRank L (affineBalances U lam ∩ {ℓ | realSlack ℓ ≤ d}) :=
  arrangement_wallRank U lam d e he (hyperDualRegular_iff_simple.mp h)

namespace PartIIData

variable (P : PartIIData W lam)

include P in
theorem injective : Function.Injective (normalMap W) :=
  affineBalances_injective _ lam P.hne P.hbox

variable [Nonempty ι]

include P in
theorem axis (hdim : Fintype.card σ = n+1) :
    ∃ (L : Axis (Fin n) →L[ℂ] (ι → ℂ)) (e : (σ → ℂ) ≃ₗ[ℂ] Axis (Fin n)),
      (∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (normalMap W v i : ℂ)) ∧
      (∀ i, L (1,0) i ≠ 0) :=
  generic_axis (normalMap W) W (normalMap_apply W) P.hnormal hdim

/-- No choice of axial coordinates occurs in the regular value test
for the original cut. The proof chooses coordinates to build local sections. -/
theorem residual_iff (hd : 0 < d) (x : σ → ℝ) :
    ResidualQuotientRegular P.injective lam d x ↔
      RegularLevel (fun i => normalMap W x i + (lam i : ℝ)) d := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨v,hv⟩ := P.hnormal i
  have hpos : 0 < Fintype.card σ := by
    by_contra! hn
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    exact hv (by simp [normalMap_apply])
  obtain ⟨L,e,he,_⟩ := P.axis (n := Fintype.card σ - 1) (by omega)
  have hL := arrangement_injective P.injective e he
  exact (residualQuotientRegular_iff P.injective x).trans
    (originalResidualRegular_iff e he hL P.injective lam hd P.hne P.hnormal x)

variable {κ : Type} [Fintype κ] {L : Axis κ →L[ℂ] (ι → ℂ)}

/-- The same test using smooth lifts on an arbitrary member of
the family agrees with the tangent quotient test on the original cut. -/
theorem family_iff (hL : Function.Injective L) (hd : 0 < d)
    (t : ℝ) (K : Subgroup (ι → Circle)) (x : σ → ℝ) :
    ResidualRegular L lam P.injective K d t x ↔ ResidualQuotientRegular P.injective lam d x :=
  (residualRegular_iff hL P.injective lam K t hd P.hne P.hnormal x).trans
    (P.residual_iff hd x).symm

/-- Identify the actual domain of the smooth atlas by residual values. -/
theorem regularCut_iff (hd : 0 < d) {K : Subgroup (ι → Circle)} {t : ℝ}
    (y : CutOrbit L (affineBalances (normalMap W) lam) d t K) :
    y ∈ regularCut L (affineBalances (normalMap W) lam) d t K ↔
      ResidualQuotientRegular P.injective lam d (residualMoment lam P.injective K y) := by
  rw [P.residual_iff hd,residualMoment_balance]
  rfl

end PartIIData

end Cutting.Degeneration.Transport

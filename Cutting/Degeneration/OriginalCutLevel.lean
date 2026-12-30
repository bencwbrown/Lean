module

public import Cutting.Degeneration.RotationRegular
public import Cutting.Degeneration.AffineBalances
public import Cutting.Degeneration.CutOrbit

/-!
# The original compact moment level inside the family

At parameter one the transverse variable vanishes. The complex
product equation expresses that both real components of the complex
moment have zero class modulo the image of U. Thus forgetting the
two fixed coordinates gives exactly the original cut equations.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ σ : Type}
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} {L : Axis κ →L[ℂ] (ι → ℂ)}
variable (e : (σ → ℂ) ≃ₗ[ℂ] Axis κ)
    (he : ∀ v : σ → ℝ, ∀ i, L (e (fun j => (v j : ℂ))) i = (U v i : ℂ))

private theorem realMoment_iff (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (lam : ι → ℤ) (m : ι → ℝ) :
    U.range.mkQ m = U.range.mkQ (fun i => (lam i : ℝ)) ↔
      m ∈ affineBalances U lam := by
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,funext fun i => by simp [hx]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,funext fun i => by simp⟩

include he

private theorem productMoment_iff (q : ι → ℂ) :
    U.range.mkQ (fun i => (q i).re) = 0 ∧ U.range.mkQ (fun i => (q i).im) = 0 ↔
      ∃ b, q = L b := by
  simp only [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨e (fun j => (x j : ℂ)) + Complex.I • e (fun j => (y j : ℂ)),?_⟩
    funext i
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,he,hx,hy]
    rw [mul_comm,Complex.re_add_im]
  · rintro ⟨b,rfl⟩
    obtain ⟨z,rfl⟩ := e.surjective b
    have formula (i : ι) :
        L (e z) i = (U (fun j => (z j).re) i : ℂ) + Complex.I * (U (fun j => (z j).im) i : ℂ) := by
      have hz : z = (fun j => ((z j).re : ℂ)) + Complex.I • (fun j => ((z j).im : ℂ)) := by
        funext j
        rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm,Complex.re_add_im]
      conv_lhs => rw [hz]
      rw [map_add,map_smul,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,he]
    refine ⟨⟨fun j => (z j).re,?_⟩,⟨fun j => (z j).im,?_⟩⟩ <;>
      funext i <;> simp [formula]

theorem hyperMoment_level_iff (lam : ι → ℤ) (p : Ambient ι κ) :
    hyperMoment U (p.2.1,p.2.2.1) = (U.range.mkQ (fun i => (lam i : ℝ)), 0, 0) ↔
      balance p ∈ affineBalances U lam ∧ ∃ b, products p = L b := by
  simp only [hyperMoment,Prod.mk.injEq]
  exact and_congr (realMoment_iff U lam (balance p)) (productMoment_iff e he (products p))

variable [Fintype ι] [Fintype κ]

/-- All representatives at parameter one have zero transverse entry,
and the remaining coordinates obey exactly the combined moment level. -/
theorem originalCutLevel_iff (lam : ι → ℤ) (d : ℝ) (p : Ambient ι κ) :
    p ∈ cutLocus L (affineBalances U lam) d 1 ↔
      p.1 = 1 ∧ p.2.2.2.1 = 0 ∧
      combinedCutMoment U ((p.2.1,p.2.2.1),p.2.2.2.2) =
        ((U.range.mkQ (fun i => (lam i : ℝ)), 0, 0), d) := by
  rw [combinedCutMoment, Prod.mk.injEq, hyperMoment_level_iff e he]
  have ha (hz : p.2.2.2.1 = 0) :
      amount p = fibreRotationMoment (p.2.1,p.2.2.1) + coordMoment p.2.2.2.2 := by
    simp [amount,hz,fibreRotationMoment,coordMoment_zero]
  constructor
  · rintro ⟨⟨⟨⟨b,hb,hz⟩,_,hd⟩,ht⟩,hm⟩
    have ht' : p.1 = 1 := by simpa using ht
    have hz' : p.2.2.2.1 = 0 := by simpa [ht'] using hz.symm
    exact ⟨ht',hz',⟨hm,b,hb⟩,(ha hz').symm.trans hd⟩
  · rintro ⟨ht,hz,⟨hm,b,hb⟩,hd⟩
    exact ⟨⟨⟨⟨b,hb,by simp [ht,hz]⟩,rfl,(ha hz).trans hd⟩,by simp [ht]⟩,hm⟩

theorem combinedCutMoment_iff (lam : ι → ℤ) (d : ℝ) (p : ((ι → ℂ) × (ι → ℂ)) × ℂ) :
    combinedCutMoment U p = ((U.range.mkQ (fun i => (lam i : ℝ)), 0, 0), d) ↔
      (1,p.1.1,p.1.2,0,p.2) ∈ cutLocus L (affineBalances U lam) d 1 := by
  rw [originalCutLevel_iff e he]
  simp

end Cutting.Degeneration.Transport

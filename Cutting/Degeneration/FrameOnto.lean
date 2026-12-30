module

public import Cutting.Degeneration.CutFrame

/-!
# Every tagged character comes from a metric point

Construct the inverse using s, and then verify that the decoder
recovers each original slot.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {A : ι → Fin n → ℂ}
  {c : ι → ℂ} {R : (ι → ℂ) →L[ℂ] Axis (Fin n)} {t : ℝ}

omit [Fintype ι] in
theorem CutFrame.onto (H : CutFrame L A c R) (t : ℝ)
    (φ : Tagged (axis A (t : ℂ)) →ₐ[ℂ] ℂ) :
    ∃ x : pointsAt L t, H.eval x = φ := by
  obtain ⟨z,q,h,b,rfl⟩ := pairPoint_surj _ φ
  let s : Fin n → ℂ := fun j => q j.succ.succ
  let v : Axis (Fin n) := (q 0, (t : ℂ) • s)
  let p : Ambient ι (Fin n) := (t, fun i => z (.inl i), fun i => c i * z (.inr i),
    (1-(t : ℂ)) • s, q (Fin.succ 0))
  have hp : products p = L v := by
    funext i
    change z (.inl i) * (c i * z (.inr i)) = L v i
    rw [mul_left_comm,h,eval_axis,H.form,Finset.mul_sum]
    simp only [v,Pi.smul_apply,smul_eq_mul,s]
    simp_rw [mul_left_comm (t : ℂ) (A i _)]
  have hv : p ∈ family L := ⟨v,hp,smul_comm _ _ _⟩
  have hz : pairCoords c p = z := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact mul_div_cancel_left₀ _ (H.nz i)
  have hq : slotCoords R p = q := by
    funext j
    unfold slotCoords
    rw [hp,H.left v]
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => ?_) k) j <;>
      simp only [Fin.cons_zero, Fin.cons_succ, v, p, s, Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have he : physical t (tagged b p) = p := physical_tagged t b p rfl
  let x : pointsAt L t := ⟨tagged b p,show physical t (tagged b p) ∈ family L from he.symm ▸ hv⟩
  have he' : physical t x.val = p := he
  refine ⟨x,?_⟩
  unfold eval
  have h1 : pairCoords c (physical t x.val) = z := by rw [he',hz]
  have h2 : slotCoords R (physical t x.val) = q := by rw [he',hq]
  congr 1

end Cutting.Degeneration.Transport

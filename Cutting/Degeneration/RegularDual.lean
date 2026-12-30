module

public import Cutting.Degeneration.CutWeights
public import Cutting.Degeneration.ActiveDual

/-!
# Integral coordinates for a local slice

The strict slack inequality supplies a monomial of cutting weight one
which is nonzero at the point. It can be a tail coordinate or a product
of paired coordinates. Each pair then contributes its positive weight
via the positive coordinate or the quotient of this monomial by the
negative coordinate. The resulting Laurent exponents split the action
on every coordinate, including those vanishing at the point.
-/

@[expose] public noncomputable section

open Cutting.Hypertoric
namespace Cutting.Degeneration.Transport

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem cutting_anchor (x : ArrayPoint ι n) (t : ℝ) (d : ℕ)
    (h : RegularLevel (balance (physical t x)) d) (ha : amount (physical t x) = d) :
    (∃ j : Option (Fin n), x (some (.inr j)) ≠ 0) ∨
      ∃ i, x (some (.inl (.inl i))) ≠ 0 ∧ x (some (.inl (.inr i))) ≠ 0 := by
  by_contra! he
  have hp (i : ι) : coordMoment (x (some (.inl (.inl i)))) = 0 ∨
      coordMoment (x (some (.inl (.inr i)))) = 0 := by
    by_cases hz : x (some (.inl (.inl i))) = 0
    · exact .inl (by rw [hz,coordMoment_zero])
    exact .inr (by rw [he.2 i hz,coordMoment_zero])
  have hs := (realSlack_eq_sum_iff (a := fun i => coordMoment (x (some (.inl (.inl i)))))
    (b := fun i => coordMoment (x (some (.inl (.inr i))))) (fun _ => coordMoment_nonneg _)
    (fun _ => coordMoment_nonneg _)).mpr hp
  apply h.1.ne
  exact hs.trans (by simpa [amount,physical,he.1] using ha)

section Characters

variable {I J : Type} [Fintype I] {w : J → I → ℤ} {z : I → ℂ} {u v : J → ℤ}

private def ActiveCharacter (w : J → I → ℤ) (z : I → ℂ) (u : J → ℤ) : Prop :=
  ∃ b : I → ℤ, (∀ i, z i = 0 → b i = 0) ∧ ∀ j, ∑ i, b i * w j i = u j

private theorem active_single (w : J → I → ℤ) (z : I → ℂ) (i : I) (hi : z i ≠ 0) :
    ActiveCharacter w z (fun j => w j i) := by
  classical
  refine ⟨Pi.single i 1,?_,?_⟩
  · intro k hk
    have hki : k ≠ i := by rintro rfl; exact hi hk
    exact Pi.single_eq_of_ne hki _
  intro j
  simp [Pi.single_apply]

private theorem active_add (hu : ActiveCharacter w z u) (hv : ActiveCharacter w z v) :
    ActiveCharacter w z (fun j => u j + v j) := by
  obtain ⟨a,ha,hu⟩ := hu
  obtain ⟨b,hb,hv⟩ := hv
  refine ⟨a + b,fun i hi => by simp [ha i hi,hb i hi],?_⟩
  intro j
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hu,hv]

private theorem active_sub (hu : ActiveCharacter w z u) (hv : ActiveCharacter w z v) :
    ActiveCharacter w z (fun j => u j - v j) := by
  obtain ⟨a,ha,hu⟩ := hu
  obtain ⟨b,hb,hv⟩ := hv
  refine ⟨a - b,fun i hi => by simp [ha i hi,hb i hi],?_⟩
  intro j
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,hu,hv]

end Characters

theorem regular_dual (P : ι → ι → ℤ) (lam : ι → ℤ) (d : ℕ) (t : ℝ) (x : ArrayPoint ι n)
    (h : RegularLevel (balance (physical t x)) d) (ha : amount (physical t x) = d)
    (hid : ∀ j k, ∑ i, P j i * P i k = P j k) :
    ∃ B, ActiveDual (rows n P lam d) x B := by
  let w := fun (j : Option ι) (i : Position ι n) => rows n P lam d j (some i)
  let z := fun i => x (some i)
  let γ := fun k => w k (.inr none)
  let r := fun i k => w k (.inl (.inl i))
  have hγ : ActiveCharacter w z γ := by
    rcases cutting_anchor x t d h ha with ⟨j,hj⟩ | ⟨i,hi,hi'⟩
    · have he : γ = fun k => w k (.inr j) := by funext k; cases k <;> rfl
      rw [he]
      exact active_single w z _ hj
    have he : γ = fun k => w k (.inl (.inl i)) + w k (.inl (.inr i)) := by
      funext k
      cases k <;> simp [γ,w,rows]
    rw [he]
    exact active_add (active_single w z _ hi) (active_single w z _ hi')
  have hr (i : ι) : ActiveCharacter w z (r i) := by
    by_cases hz : z (.inl (.inl i)) ≠ 0
    · exact active_single w z _ hz
    have hw : z (.inl (.inr i)) ≠ 0 := by
      intro hw
      apply h.2 i
      change coordMoment (z (.inl (.inl i))) - coordMoment (z (.inl (.inr i))) = 0
      rw [not_ne_iff.mp hz,hw,sub_self]
    have he : r i = fun k => γ k - w k (.inl (.inr i)) := by
      funext k
      cases k <;> simp [r,γ,w,rows]
    rw [he]
    exact active_sub hγ (active_single w z _ hw)
  let χ : Option ι → Option ι → ℤ := fun i => i.elim γ r
  have hχ : ∀ j, ActiveCharacter w z (χ j) := by
    rintro (_|i)
    · exact hγ
    exact hr i
  unfold ActiveCharacter at hχ
  choose B hB hrow using hχ
  refine ⟨B,hB,?_⟩
  intro k i
  change ∑ j, w j i * (∑ l, B j l * w k l) = w k i
  simp only [hrow]
  have ht (i k : ι) : ∑ j, P j i * P k j = P k i := by
    rw [← hid k i]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rcases k with _|k <;> rcases i with (i|i)|j <;>
    simp [Fintype.sum_option,χ,γ,r,w,rows,ht]

end Cutting.Degeneration.Transport

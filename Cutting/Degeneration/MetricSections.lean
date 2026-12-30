module

public import Cutting.Degeneration.CutFrame
public import Cutting.Degeneration.CutNeutral
public import Cutting.Degeneration.RayAgree
public import Cutting.Degeneration.ConePoint

/-!
# Invariant metric monomials are evaluations of sections

The metric monomial in w,U differs from a raw monomial in w/c,s
by a scalar. The scalar may vanish at t = 1. We only multiply by it.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι : Type} [Fintype ι] {n : ℕ}

variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {A : ι → Fin n → ℂ}
  {c : ι → ℂ} {R : (ι → ℂ) →L[ℂ] Axis (Fin n)} {t : ℝ}
variable {M : Type} [AddCommGroup M] {P : ι → ι → ℤ} {D : M →+ (ι → ℤ)} {lam : ι → ℤ}
  {E : Set (ι → ℝ)} {K : Subgroup (ι → Circle)}

open AddMonoidAlgebra

abbrev CutRing (A : ι → Fin n → ℂ) (D : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ) (t : ℝ) :=
  ↥(ray (axis A (t : ℂ)) D lam d (axis_linear _ _))

abbrev cutGrade (A : ι → Fin n → ℂ) (D : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℕ) (t : ℝ) :
    ℕ → Submodule ℂ (CutRing A D lam d t) := fibreGrade A D lam d (t : ℂ)

def CutFrame.value (H : CutFrame L A c R) (D : M →+ (ι → ℤ)) (lam : ι → ℤ)
    (d : ℕ) (x : pointsAt L t) : CutRing A D lam d t →ₐ[ℂ] ℂ :=
  (H.eval x).comp (ray (axis A (t : ℂ)) D lam d (axis_linear _ _)).val

def slotPowers (v : Option (Position ι n) → ℕ) : Slots n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons 0 (Fin.cons (v (some (.inr none)))
    fun j => v (some (.inr (some j)))))

omit [Fintype ι] in
theorem slotPowers_degree (v : Option (Position ι n) → ℕ) :
    (slotPowers v).degree = ∑ j : Option (Fin n), v (some (.inr j)) := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ,Fintype.sum_option]
  simp [slotPowers]

theorem CutFrame.metric_raw (H : CutFrame L A c R) (x : pointsAt L t)
    (v : Option (Position ι n) → ℕ) :
    (∏ i, x.val i ^ v i) =
      ((∏ i, c i ^ v (some (.inl (.inr i)))) *
        ∏ j : Fin n, (1 - (t : ℂ)) ^ v (some (.inr (some j)))) *
        H.eval x (single (v none) (raw (axis A (t : ℂ)) (pairPowers v) (slotPowers v))) := by
  let p := physical t x.val
  have hw (i : ι) : x.val (some (.inl (.inr i))) = c i * pairCoords c p (.inr i) :=
    (mul_div_cancel₀ _ (H.nz i)).symm
  have hu (j : Fin n) : x.val (some (.inr (some j))) = (1 - (t : ℂ)) * slotCoords R p j.succ.succ :=
    (H.decode (p := p) x.property j).2
  have hy : x.val (some (.inr none)) = slotCoords R p (Fin.succ 0) := by
    simp only [slotCoords,Fin.cons_succ,Fin.cons_zero]; rfl
  unfold eval
  rw [pairPoint_raw,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fintype.prod_option,Fintype.prod_sum_type,slotPowers,pairPowers_apply,
    Finsupp.equivFunOnFinite_symm_apply_apply,Fin.cons_zero,Fin.cons_succ,
    pow_zero,one_mul,hw,hu,hy,mul_pow,Finset.prod_mul_distrib]
  have regroup (T Z C W Y F S : ℂ) :
      T * (Z * (C * W) * (Y * (F * S))) = C * F * (Z * W * (Y * S) * T) := by ring
  exact regroup _ _ _ _ _ _ _

variable {d : ℕ}
theorem CutWeights.section (hw : CutWeights P D lam E K) (H : CutFrame L A c R) (t : ℝ)
    {v : Option (Position ι n) → ℕ} (hv : Neutral (rows n P lam d) v) :
    ∃ a ∈ cutGrade A D lam d t (v none), ∃ scalar : ℂ, ∀ x : pointsAt L t,
      (∏ i, x.val i ^ v i) = scalar * H.value D lam d x a := by
  obtain ⟨b,hβ,hD⟩ := (hw.neutral d v).mp hv
  rw [← slotPowers_degree] at hD
  exact ⟨_,raw_mem_rayGrade (axis A (t : ℂ)) D lam d (axis_linear _ _) _ b _ _ hβ hD,
    _,fun x => H.metric_raw x v⟩

theorem CutWeights.same (hw : CutWeights P D lam E K) (H : CutFrame L A c R)
    {x y : pointsAt L t}
    (he : ∀ m, ∀ a ∈ cutGrade A D lam d t m, H.value D lam d x a = H.value D lam d y a) :
    SameMonomials (rows n P lam d) x.val y.val := by
  intro v hv
  obtain ⟨a,ha,_,h⟩ := hw.section H t hv
  rw [h x,h y,he _ _ ha]

end Cutting.Degeneration.Transport

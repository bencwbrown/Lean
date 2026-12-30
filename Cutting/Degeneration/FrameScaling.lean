module

public import Cutting.Degeneration.Scales
public import Cutting.Degeneration.CutFrame
public import Cutting.Degeneration.PairPointScale
public import Cutting.Degeneration.RayAgree

/-!
# Scaling the metric coordinates and evaluating the ray

Each product zᵢwᵢ acquires the same factor γ. By linearity, both q
and v in the reconstruction of the axis coordinates scale by γ. The
same holds for s = v + U, even when the parameter is zero or one.
Consequently the tag cancels the weight of every homogeneous section.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι M : Type} [Fintype ι] [AddCommGroup M] {n : ℕ}
  {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {A : ι → Fin n → ℂ}
  {c : ι → ℂ} {R : (ι → ℂ) →L[ℂ] Axis (Fin n)} {t : ℝ}
  {D : M →+ (ι → ℤ)} {lam : ι → ℤ} {d : ℕ}

omit [Fintype ι] in
theorem products_scale {r : ι → ℂ} (hr : ∀ i, r i ≠ 0) (γ : ℂ) (p : Ambient ι (Fin n)) :
    products (rotateAmbient (Fin n) r γ γ p) = γ • products p := by
  funext i
  change r i * p.2.1 i * (γ / r i * p.2.2.1 i) = γ * (p.2.1 i * p.2.2.1 i)
  rw [mul_mul_mul_comm, mul_div_cancel₀ _ (hr i)]

theorem Scales.mem {x y : ArrayPoint ι n} (hs : Scales D lam d t x y)
    (hx : x ∈ pointsAt L t) : y ∈ pointsAt L t := by
  obtain ⟨r,γ,hr,_,_,he,_⟩ := hs
  obtain ⟨b,hb,hu⟩ := hx
  change physical t y ∈ family L
  rw [he]
  refine ⟨γ • b, ?_, ?_⟩
  · rw [products_scale hr, hb, map_smul]
  · change (1 - (physical t x).1) • (γ • b.2) =
      (physical t x).1 • (γ • (physical t x).2.2.2.1)
    rw [smul_comm (1 - (physical t x).1), hu, smul_comm γ]

omit [Fintype ι] in
theorem slotCoords_scale (R : (ι → ℂ) →L[ℂ] Axis (Fin n)) {r : ι → ℂ}
    (hr : ∀ i, r i ≠ 0) (γ : ℂ) (p : Ambient ι (Fin n)) (j : Slots n) :
    slotCoords R (rotateAmbient (Fin n) r γ γ p) j = γ * slotCoords R p j := by
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => ?_) k) j <;>
    simp only [slotCoords, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, products_scale hr, map_smul]
  · rfl
  · rfl
  · rw [mul_add]
    rfl

theorem Scales.equal (H : CutFrame L A c R) {x y : pointsAt L t}
    (hs : Scales D lam d t x.val y.val) (m : ℕ)
    (a : ray (axis A (t : ℂ)) D lam d (axis_linear _ _))
    (ha : a ∈ fibreGrade A D lam d (t : ℂ) m) : H.eval y a.val = H.eval x a.val := by
  obtain ⟨r,γ,hr,hγ,hD,he,hb⟩ := hs
  refine (rayGrade_proportional _ D lam d _ (H.eval y) (H.eval x) m 1 ?_ a ha).trans
    (one_mul _)
  intro v e k hβ hk
  rw [one_mul]
  refine pairPoint_raw_invariant _ D lam d _ _ (H.relation x) _ _ _ (H.relation y) _
    r γ hr hγ hD ?_ ?_ ?_ hb m v e k hβ hk
  · intro i
    rw [he]
    rfl
  · intro i
    rw [he, pairCoords, pairCoords]
    exact mul_div_assoc _ _ _
  · intro j
    rw [he, slotCoords_scale R hr]

end Cutting.Degeneration.Transport

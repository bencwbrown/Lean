module

public import Cutting.Degeneration.WallContinuation
public import Cutting.Degeneration.WallDependence
import Mathlib.Tactic.NormNum

/-!
# Joining the compact time intervals

The compact set controlling a trajectory may depend on the final
time `T < 1`. Solutions obtained on two different strips agree up to
the smaller time, by uniqueness on the union of the two compact sets.
We keep a fixed solution for small times, including negative times,
to obtain an ordinary derivative at the starting point.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace Cutting.Degeneration.Transport

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [TopologicalSpace X] {f : E → E} {U : Set E} {K : ℝ → Set E} {start : X → E}

private def stripTime (t : ℝ) : Ico (0 : ℝ) 1 :=
  if ht : t ∈ Ico ((1 : ℝ) / 2) 1 then
    ⟨t, (show (0 : ℝ) ≤ 1 / 2 by norm_num).trans ht.1, ht.2⟩
  else ⟨3 / 4, by norm_num, by norm_num⟩

private theorem le_stripTime {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : t ≤ (stripTime t : ℝ) := by
  unfold stripTime
  split
  · exact le_rfl
  · next h =>
    have hh : t < 1 / 2 := lt_of_not_ge fun h' => h ⟨h', ht.2⟩
    exact hh.le.trans (show (1 : ℝ) / 2 ≤ 3 / 4 by norm_num)

/-- A continuous family of initial points admits a jointly continuous
flow on the half-open interval `[0, 1)`. The trapping sets need not be
nested. -/
theorem wall_gluing (ho : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hk : ∀ T ∈ Ico (0 : ℝ) 1, IsCompact (K T))
    (hs : ∀ T ∈ Ico (0 : ℝ) 1, K T ⊆ U) (h0 : Continuous start)
    (hx : ∀ T ∈ Ico (0 : ℝ) 1, ∀ x, start x ∈ K T)
    (keep : ∀ T ∈ Ico (0 : ℝ) 1, ∀ x (p : ℝ → E) (D : Set ℝ),
      Convex ℝ D → 0 ∈ D → p 0 = start x → MapsTo p D U →
      (∀ t ∈ D, HasDerivAt p (f (p t)) t) → ∀ t ∈ D ∩ Icc 0 T, p t ∈ K T) :
    ∃ P : ℝ → X → E, P 0 = start ∧
      (∀ T ∈ Ico (0 : ℝ) 1, ∀ x t, t ∈ Icc 0 T → P t x ∈ K T) ∧
      (∀ x t, t ∈ Ico (0 : ℝ) 1 → HasDerivAt (fun s => P s x) (f (P t x)) t) ∧
      ContinuousOn (fun z : ℝ × X => P z.1 z.2) (Ico 0 1 ×ˢ univ) := by
  have hloc : ∀ (T : Ico (0 : ℝ) 1) (x : X), ∃ q : ℝ → E, q 0 = start x ∧
      MapsTo q (Icc 0 T.val) (K T) ∧ ∀ t ∈ Icc 0 T.val, HasDerivAt q (f (q t)) t := by
    intro T x
    obtain ⟨D, q, _, hc, hz, ht, hq, _, hd, hm⟩ := wall_continue ho hf
      (hk _ T.property) (hs _ T.property) T.property.1 (hx _ T.property x) (keep _ T.property x)
    exact ⟨q, hq, hm, fun t h => hd t (hc.ordConnected.out hz ht h)⟩
  choose Q hQ₀ hQK hQd using hloc
  let P : ℝ → X → E := fun t x => Q (stripTime t) x t
  have hP₀ : P 0 = start := funext (hQ₀ (stripTime 0))
  have hagree (T : Ico (0 : ℝ) 1) (x : X) (t : ℝ) (ht : t ∈ Icc 0 T.val) :
      P t x = Q T x t := by
    let S := stripTime t
    have hS : t ≤ S.val := le_stripTime ⟨ht.1, ht.2.trans_lt T.property.2⟩
    have h₁ : Icc 0 t ⊆ Icc 0 S.val := Icc_subset_Icc_right hS
    have h₂ : Icc 0 t ⊆ Icc 0 T.val := Icc_subset_Icc_right ht.2
    exact wall_unique hf ((hk _ S.property).union (hk _ T.property))
      (union_subset (hs _ S.property) (hs _ T.property)) ht.1
      (p := Q S x) (q := Q T x)
      (fun _ h => .inl (hQK S x (h₁ h))) (fun _ h => .inr (hQK T x (h₂ h)))
      (fun u h => hQd S x u (h₁ h)) (fun u h => hQd T x u (h₂ h))
      ((hQ₀ S x).trans (hQ₀ T x).symm) (right_mem_Icc.mpr ht.1)
  have hPK : ∀ T ∈ Ico (0 : ℝ) 1, ∀ x t, t ∈ Icc 0 T → P t x ∈ K T := by
    intro T hT x t ht
    rw [hagree ⟨T, hT⟩ x t ht]
    exact hQK ⟨T, hT⟩ x ht
  have hPd : ∀ x t, t ∈ Ico (0 : ℝ) 1 → HasDerivAt (fun s => P s x) (f (P t x)) t := by
    intro x t ht
    rcases ht.1.eq_or_lt with he | hp
    · subst t
      apply (hQd (stripTime 0) x 0 (left_mem_Icc.mpr (stripTime 0).property.1)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs'
      have he : stripTime s = stripTime 0 := by
        unfold stripTime
        rw [dite_eq_right (show s ∉ Ico ((1 : ℝ) / 2) 1 from fun h => hs'.not_ge h.1),
          dite_eq_right (by norm_num)]
      exact congrArg (fun T => Q T x s) he
    · obtain ⟨T, htT, hT⟩ := exists_between ht.2
      let S : Ico (0 : ℝ) 1 := ⟨T, ht.1.trans htT.le, hT⟩
      rw [hagree S x t ⟨ht.1, htT.le⟩]
      apply (hQd S x t ⟨ht.1, htT.le⟩).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hp htT] with s hs'
      exact hagree S x s (Ioo_subset_Icc_self hs')
  refine ⟨P, hP₀, hPK, hPd, ?_⟩
  rintro ⟨t, x⟩ ht
  obtain ⟨T, htT, hT⟩ := exists_between ht.1.2
  have hT' : T ∈ Ico (0 : ℝ) 1 := ⟨ht.1.1.trans htT.le, hT⟩
  have hc := wall_continuous hf (hk _ hT') (hs _ hT') hT'.1 (P := P)
    (by rwa [hP₀]) (hPK _ hT') (fun y s h => hPd y s ⟨h.1, h.2.trans_lt hT⟩)
  refine (hc (x := (t, x)) ⟨⟨ht.1.1, htT.le⟩, trivial⟩).mono_of_mem_nhdsWithin ?_
  have ha : ∀ᶠ z : ℝ × X in 𝓝 (t, x), z.1 < T :=
    continuousAt_fst.preimage_mem_nhds (gt_mem_nhds htT)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ha] with z hz hz'
  exact ⟨⟨hz.1.1, hz'.le⟩, trivial⟩

end Cutting.Degeneration.Transport

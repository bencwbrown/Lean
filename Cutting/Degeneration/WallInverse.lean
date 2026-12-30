module

public import Cutting.Degeneration.WallTransport
public import Cutting.Degeneration.WallReverse
public import Cutting.Degeneration.CutSurjection
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Reversibility up to every positive time and surjectivity at zero

Starting at an arbitrary point of the target positive fibre, the
opposite field remains on the same compact strip and reaches parameter
one. On any such strip uniqueness works in both directions. We only
take the limit of the forward flow at zero.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d s t T : ℝ}
variable {p : Ambient ι κ}
variable {F : ℝ → cutLocus L A d 1 → Ambient ι κ} {c : ι → ℂ}

namespace CutFlow

variable (H : CutFlow L A d F)
variable (hL : Function.Injective L)
  (hA : IsCompact (A ∩ {ℓ | realSlack ℓ ≤ d}))
  (hr : WallRank L (A ∩ {ℓ | realSlack ℓ ≤ d}))

include H hL hA hr

theorem positive_onto (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (z : cutLocus L A d t) :
    ∃ x, F t x = z.val := by
  have hT := sub_nonneg.mpr ht.2
  have hlt := sub_lt_self (1 : ℝ) ht.1
  have hz := mem_wallStrip (T := 1-t) z.property ⟨(sub_sub_cancel 1 t).le,ht.2⟩
  have keep (q : ℝ → Ambient ι κ) (D : Set ℝ) (hc : Convex ℝ D) (h0 : 0 ∈ D)
      (he : q 0 = z.val) (hu : MapsTo q D (wallDomain hL))
      (hd : ∀ u ∈ D, HasDerivAt q (-(wallField hL (q u))) u) :
      (∀ u ∈ D ∩ Icc 0 (1-t), q u ∈ wallStrip L A d (1-t)) ∧
      (1-t ∈ D → q (1-t) ∈ cutLocus L A d 1) := by
    have hi : q 0 ∈ cutLocus L A d t := he.symm ▸ z.property
    have hm (u : ℝ) (h : u ∈ D) : q u ∈ cutLocus L A d (t+u) := by
      simpa only [neg_one_mul, sub_neg_eq_add] using
        (wall_motion (a := -1) hc h0 hi hu (by simpa only [neg_one_smul] using hd) h)
    refine ⟨fun u h => mem_wallStrip (hm u h.1) ?_, fun h => ?_⟩
    · rw [sub_sub_cancel]
      exact ⟨le_add_of_nonneg_right h.2.1, add_le_of_le_sub_left h.2.2⟩
    · simpa only [add_sub_cancel] using hm (1-t) h
  obtain ⟨x,hx,hrev⟩ := wall_reverse (wallDomain_open hL) (wallField_smooth hL)
    (wallStrip_compact hL hA _) (wallStrip_subset hL hr hlt) hT hz keep
  let a : cutLocus L A d 1 := ⟨x,hx⟩
  obtain ⟨hm,hd⟩ := elapsed_path (q := fun s => F s a) hL hr
    (fun s hs => ⟨H.cut_mem hL a hs,H.derivative a s hs⟩) hlt
  refine ⟨a,?_⟩
  have he := hrev _ (by rw [sub_zero,H.start]) hm hd
  simpa only [sub_sub_cancel] using he

theorem positive_injective (ht : t ∈ Ioc (0 : ℝ) 1) : Function.Injective (F t) := by
  intro x y hxy
  let T := 1-t
  have hT : 0 ≤ T := sub_nonneg.mpr ht.2
  have hlt : T < 1 := sub_lt_self _ ht.1
  let p := fun (x : cutLocus L A d 1) (u : ℝ) => F (1-(T-u)) x
  have hpath (x : cutLocus L A d 1) :
      MapsTo (p x) (Icc 0 T) (wallStrip L A d T) ∧
      ∀ u ∈ Icc 0 T, HasDerivAt (p x) (-(wallField hL (p x u))) u := by
    obtain ⟨hm,hd⟩ := elapsed_path (q := fun s => F s x) hL hr
      (fun s hs => ⟨H.cut_mem hL x hs,H.derivative x s hs⟩) hlt
    have hu (u : ℝ) (h : u ∈ Icc 0 T) : T-u ∈ Icc 0 T :=
      ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
    exact ⟨fun _ h => hm (hu _ h),fun u h => (hd _ (hu _ h)).comp_const_sub T u⟩
  have he : p x 0 = p y 0 := by simpa only [p,T,sub_zero,sub_sub_cancel] using hxy
  have h := wall_unique (f := fun v => -(wallField hL v))
    (fun v hv => (wallField_smooth hL v hv).neg)
    (wallStrip_compact hL hA T) (wallStrip_subset hL hr hlt) hT
    (hpath x).1 (hpath y).1 (hpath x).2 (hpath y).2 he (right_mem_Icc.mpr hT)
  exact Subtype.ext (by simpa only [p,sub_self,sub_zero,H.start] using h)

theorem positive_homeomorph (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∃ e : cutLocus L A d 1 ≃ₜ cutLocus L A d t, ∀ x, (e x).val = F t x := by
  let _ : CompactSpace (cutLocus L A d 1) :=
    isCompact_iff_compactSpace.mp (cutLocus_compact_of_slack hL hA 1)
  let f : cutLocus L A d 1 → cutLocus L A d t := fun x => ⟨F t x,H.cut_mem hL x ht⟩
  have hf : Continuous f := continuous_induced_rng.mpr <|
    H.continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht,mem_univ x⟩)
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ h => H.positive_injective hL hA hr ht (congrArg Subtype.val h),fun y => ?_⟩
    obtain ⟨x,hx⟩ := H.positive_onto hL hA hr t ht y
    exact ⟨x,Subtype.ext hx⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf,fun _ => rfl⟩

theorem central_onto (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) :
    Function.Surjective (H.toCentral hL haxis hc) :=
  H.onto_of_positive hL haxis hc (H.positive_onto hL hA hr)

end CutFlow

end Cutting.Degeneration.Transport

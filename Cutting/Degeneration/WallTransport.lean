module

public import Cutting.Degeneration.WallMotion
public import Cutting.Degeneration.WallGluing
public import Cutting.Degeneration.WallEquivariance
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Jointly continuous transport for every strictly positive parameter

Elapsed time is u = 1 − τ. On each strip 0 ≤ u ≤ T < 1 the
compactness and rank assumptions give a common continuation domain
for all starting points, including those on arrangement walls.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

open Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d s t T : ℝ}
variable {p : Ambient ι κ}

variable (hL : Function.Injective L)
  (hA : IsCompact (A ∩ {ℓ | realSlack ℓ ≤ d}))
  (hr : WallRank L (A ∩ {ℓ | realSlack ℓ ≤ d}))

private theorem one_sub_time (ht : t ∈ Ioc (0 : ℝ) 1) : 1-t ∈ Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_lt_self _ ht.1⟩

include hL hA hr in
theorem cutFlow_exists : ∃ F, CutFlow L A d F := by
  let start : cutLocus L A d 1 → Ambient ι κ := Subtype.val
  have hx (T : ℝ) (hT : T ∈ Ico (0 : ℝ) 1) (x : cutLocus L A d 1) :
      start x ∈ wallStrip L A d T :=
    mem_wallStrip x.property ⟨sub_le_self _ hT.1,le_rfl⟩
  have hk (T : ℝ) (_ : T ∈ Ico (0 : ℝ) 1) (x : cutLocus L A d 1)
      (q : ℝ → Ambient ι κ) (D : Set ℝ) (hc : Convex ℝ D) (hz : 0 ∈ D)
      (h0 : q 0 = start x) (hu : MapsTo q D (wallDomain hL))
      (hd : ∀ u ∈ D, HasDerivAt q (wallField hL (q u)) u)
      (u : ℝ) (hu' : u ∈ D ∩ Icc 0 T) : q u ∈ wallStrip L A d T := by
    have hi : q 0 ∈ cutLocus L A d 1 := h0.symm ▸ x.property
    have hm := wall_motion (a := 1) hc hz hi hu (by simpa only [one_smul] using hd) hu'.1
    rw [one_mul] at hm
    exact mem_wallStrip hm ⟨sub_le_sub_left hu'.2.2 _, sub_le_self _ hu'.2.1⟩
  obtain ⟨P,h0,hm,hd,hc⟩ := wall_gluing (wallDomain_open hL) (wallField_smooth hL)
    (fun T _ => wallStrip_compact hL hA T) (fun _ hT => wallStrip_subset hL hr hT.2)
    (show Continuous start from continuous_subtypeVal) hx hk
  have level (x : cutLocus L A d 1) (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
      P u x ∈ cutLocus L A d (1-u) := by
    have hD : Icc 0 u ⊆ Ico (0 : ℝ) 1 := fun _ h => ⟨h.1,lt_of_le_of_lt h.2 hu.2⟩
    have hi : P 0 x ∈ cutLocus L A d 1 := by rw [h0]; exact x.property
    have h := wall_motion (q := fun s => P s x) (a := 1) (convex_Icc 0 u)
      (left_mem_Icc.mpr hu.1) hi
      (fun _ hv => wallStrip_subset hL hr hu.2 (hm u hu x _ hv))
      (fun v hv => by rw [one_smul]; exact hd x v (hD hv)) (right_mem_Icc.mpr hu.1)
    rwa [one_mul] at h
  refine ⟨fun t x => P (1-t) x, fun x => ?_, fun x t ht => ?_,
    fun x t ht => ?_, fun x t ht => ?_, ?_⟩
  · rw [sub_self, h0]
  · exact (level x _ (one_sub_time ht)).1.1.1
  · simpa only [sub_sub_cancel] using (level x _ (one_sub_time ht)).1.2
  · have hu := one_sub_time ht
    have hm' := hm _ hu x _ (right_mem_Icc.mpr hu.1)
    rw [← wallField_eq (wallStrip_subset hL hr hu.2 hm') hm'.1]
    exact (hd x _ hu).comp_const_sub 1 t
  · exact hc.comp (f := fun z : ℝ × cutLocus L A d 1 => (1-z.1,z.2)) (s := Ioc 0 1 ×ˢ univ)
      ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ h => ⟨one_sub_time h.1,mem_univ _⟩)

include hL hr in
theorem elapsed_path {q : ℝ → Ambient ι κ}
    (hq : ∀ t ∈ Ioc (0 : ℝ) 1, q t ∈ cutLocus L A d t ∧
      HasDerivAt q (-(familyField L (q t))) t) (hT : T < 1) :
    MapsTo (fun u => q (1-u)) (Icc 0 T) (wallStrip L A d T) ∧
    ∀ u ∈ Icc 0 T, HasDerivAt (fun v => q (1-v)) (wallField hL (q (1-u))) u := by
  have hu (u : ℝ) (h : u ∈ Icc 0 T) : 1-u ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (lt_of_le_of_lt h.2 hT),sub_le_self _ h.1⟩
  have hm : MapsTo (fun u => q (1-u)) (Icc 0 T) (wallStrip L A d T) :=
    fun _ h => mem_wallStrip (hq _ (hu _ h)).1 ⟨sub_le_sub_left h.2 _, sub_le_self _ h.1⟩
  refine ⟨hm,fun u h => ?_⟩
  have hd := (hq _ (hu u h)).2
  rw [wallField_eq (wallStrip_subset hL hr hT (hm h)) (hm h).1]
  simpa only [neg_neg] using hd.comp_const_sub 1 u

include hL hA hr in
theorem cutFlow_unique : CutUnique L A d := by
  intro p q he hp hq t ht
  have hT := one_sub_time ht
  obtain ⟨hm,hd⟩ := elapsed_path hL hr hp hT.2
  obtain ⟨hm',hd'⟩ := elapsed_path hL hr hq hT.2
  have hu := wall_unique (wallField_smooth hL) (wallStrip_compact hL hA _)
    (wallStrip_subset hL hr hT.2) hT.1 hm hm' hd hd' (by simpa only [sub_zero] using he)
    (right_mem_Icc.mpr hT.1)
  simpa only [sub_sub_cancel] using hu

end Cutting.Degeneration.Transport

module

public import Cutting.Degeneration.PhaseCoordinate
import all Cutting.Degeneration.CutGauge

/-!
# Reading individual compact phases from nonvanishing coordinates

We choose a coordinate or product carrying the common cutting phase.
Each pair phase can then be read from z, or by dividing the common
phase by the phase of w. The choices are fixed on an open
neighbourhood in the ambient space.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology Set
namespace Cutting.Degeneration.Transport

namespace ChartPhase

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {E : Set (ι → ℝ)} {d t : ℝ}

def turn (r : ι → Circle) (g : Circle) :=
  rotateAmbient κ (fun i => r i) g g

private theorem read_coordinate (p : Ambient ι κ)
    (f : Ambient ι κ → ℂ) (hf : ContDiff ℝ ∞ f) (hn : f p ≠ 0)
    (χ : (ι → Circle) → Circle → Circle)
    (hm : ∀ (r : ι → Circle) (g : Circle) (q : Ambient ι κ),
      f (turn r g q) = (χ r g : ℂ) * f q) :
    ∃ (O : Set (Ambient ι κ)) (u : Ambient ι κ → Circle), IsOpen O ∧ p ∈ O ∧
      u p = 1 ∧ (∀ q ∈ O, ContDiffAt ℝ ∞ (fun y => (u y : ℂ)) q) ∧
      ∀ q ∈ O, ∀ r g, u (turn r g q) = χ r g * u q := by
  refine ⟨{q | f q ≠ 0},fun q => relative (f p) (f q),
    isOpen_ne_fun hf.continuous continuous_const,hn,relative_self _,?_,?_⟩
  · exact fun _ h => relative_smooth _ hf.contDiffAt h
  intro q h r g
  change relative (f p) (f (turn r g q)) = χ r g * relative (f p) (f q)
  rw [hm]
  exact relative_mul _ _ h

private theorem read_cutting (p : Ambient ι κ)
    (hr : RegularLevel (balance p) d) (ha : amount p = d) :
    ∃ (O : Set (Ambient ι κ)) (u : Ambient ι κ → Circle), IsOpen O ∧ p ∈ O ∧
      u p = 1 ∧ (∀ q ∈ O, ContDiffAt ℝ ∞ (fun y => (u y : ℂ)) q) ∧
      ∀ q ∈ O, ∀ r g, u (turn r g q) = g * u q := by
  rcases active_anchor hr ha with hy|⟨j,hj⟩|⟨i,hi⟩
  · exact read_coordinate p (fun q => q.2.2.2.2) (by fun_prop) hy
      (fun _ g => g) (fun _ _ _ => rfl)
  · exact read_coordinate p (fun q => q.2.2.2.1 j) (by fun_prop) hj
      (fun _ g => g) (fun _ _ _ => rfl)
  refine read_coordinate p (fun q => q.2.1 i * q.2.2.1 i) (by fun_prop) hi
    (fun _ g => g) ?_
  intro r g q
  change ((r i : ℂ) * q.2.1 i) * ((g : ℂ) / (r i : ℂ) * q.2.2.1 i) =
    (g : ℂ) * (q.2.1 i * q.2.2.1 i)
  rw [mul_mul_mul_comm,mul_div_cancel₀ _ (Circle.coe_ne_zero _)]

theorem read_phases (a : cutLocus L E d t) (hr : RegularLevel (balance a.val) d) :
    ∃ (O : Set (Ambient ι κ)) (u : Ambient ι κ → ι → Circle) (c : Ambient ι κ → Circle),
      IsOpen O ∧ a.val ∈ O ∧ u a.val = 1 ∧ c a.val = 1 ∧
      (∀ q ∈ O, ContDiffAt ℝ ∞ (fun y => (c y : ℂ)) q ∧
        ∀ i, ContDiffAt ℝ ∞ (fun y => (u y i : ℂ)) q) ∧
      ∀ q ∈ O, ∀ r g, u (turn r g q) = r * u q ∧ c (turn r g q) = g * c q := by
  obtain ⟨D,c,hD,ha,hc,hcs,hcm⟩ := read_cutting a.val hr a.property.1.1.2.2
  have h (i : ι) : ∃ (V : Set (Ambient ι κ)) (u : Ambient ι κ → Circle),
      IsOpen V ∧ a.val ∈ V ∧ u a.val = 1 ∧
      (∀ q ∈ V, ContDiffAt ℝ ∞ (fun y => (u y : ℂ)) q) ∧
      ∀ q ∈ V, ∀ r g, u (turn r g q) = r i * u q := by
    rcases active_pair hr a.property.1.1 i with hz|hw
    · exact read_coordinate a.val (fun p => p.2.1 i) (by fun_prop) hz (fun r _ => r i)
        (fun _ _ _ => rfl)
    obtain ⟨V,w,hV,hV',hw₁,hws,hwm⟩ :=
      read_coordinate a.val (fun p => p.2.2.1 i) (by fun_prop) hw (fun r g => g / r i)
        (fun _ _ _ => rfl)
    refine ⟨D ∩ V,fun p => c p / w p,hD.inter hV,⟨ha,hV'⟩,by simp only [hc,hw₁,div_one],
      fun q hq => div_smooth (f := c) (g := w) (hcs q hq.1) (hws q hq.2),?_⟩
    intro q hq r g
    change c (turn r g q) / w (turn r g q) = r i * (c q / w q)
    rw [hcm q hq.1,hwm q hq.2,← div_mul_div_comm,div_div_cancel]
  choose V v hV ha' hv hvs hvm using h
  refine ⟨D ∩ ⋂ i, V i, fun q i => v i q,c,hD.inter (isOpen_iInter_of_finite hV),
    ⟨ha,mem_iInter.mpr ha'⟩,funext hv,hc,?_,?_⟩
  · exact fun q hq => ⟨hcs q hq.1,fun i => hvs i q (mem_iInter.mp hq.2 i)⟩
  exact fun q hq r g => ⟨funext fun i => hvm i q (mem_iInter.mp hq.2 i) r g,hcm q hq.1 r g⟩

end ChartPhase

end Cutting.Degeneration.Transport

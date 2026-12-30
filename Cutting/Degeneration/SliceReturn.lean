module

public import Cutting.Degeneration.SliceObservation
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Return maps near an orbit with finite stabiliser

Choose a transverse affine slice by averaging over the stabiliser.
The inverse function theorem gives uniqueness for small angles.
Compactness then excludes returns through the rest of the group.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E A G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- The angular description required of the compact torus. Only a
local right inverse of the exponential is needed. -/
structure SliceAction (E A G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CommGroup G] [TopologicalSpace G] where
  act : G → E →L[ℝ] E
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act g (act h x)
  continuous : Continuous (fun z : G × E => act z.1 z.2)
  exp : A → G
  exp_zero : exp 0 = 1
  exp_cont : Continuous exp
  smooth : ContDiff ℝ ∞ (fun z : A × E => act (exp z.1) z.2)
  log : G → A
  log_one : log 1 = 0
  log_cont : ContinuousAt log 1
  exp_log : ∀ᶠ g in 𝓝 (1 : G), exp (log g) = g

namespace SliceAction

variable (R : SliceAction E A G) (p : E)

def stabiliser : Subgroup G where
  carrier := {g | R.act g p = p}
  one_mem' := R.one p
  mul_mem' := by
    intro g h hg hh
    exact (R.mul g h p).trans ((congrArg (R.act g) hh).trans hg)
  inv_mem' := by
    intro g hg
    change R.act g⁻¹ p = p
    calc
      _ = R.act g⁻¹ (R.act g p) := congrArg (R.act g⁻¹) (Eq.symm hg)
      _ = p := by rw [← R.mul,inv_mul_cancel,R.one]

def velocity := fderiv ℝ (fun a => R.act (R.exp a) p) 0

omit [IsTopologicalGroup G] in
theorem observation [FiniteDimensional ℝ E] [Finite (R.stabiliser p)]
    (hi : Function.Injective (R.velocity p)) :
    ∃ B : E →L[ℝ] A, (∀ a, B (R.velocity p a) = a) ∧
      ∀ g ∈ R.stabiliser p, ∀ x, B (R.act g x) = B x := by
  apply slice_observation R.act R.mul (R.stabiliser p) (R.velocity p) hi
  intro g hg
  apply slice_velocity_fixed (R.act g) (fun a => R.act (R.exp a)) p R.smooth
  intro a
  rw [← R.mul,mul_comm,R.mul,show R.act g p = p from hg]

omit [IsTopologicalGroup G] in
/-- Compactness bounds all possible returns to a neighbourhood of p. -/
theorem near_stabiliser [CompactSpace G] {O : Set G} (ho : IsOpen O)
    (h : ∀ g ∈ R.stabiliser p, g ∈ O) :
    ∀ᶠ z in 𝓝 (p,p), ∀ g, R.act g z.1 = z.2 → g ∈ O := by
  let C := {w : G × E × E | w.1 ∉ O ∧ R.act w.1 w.2.1 = w.2.2}
  have hC : IsClosed C :=
    (ho.isClosed_compl.preimage continuous_fst).inter (isClosed_eq
      (R.continuous.comp (continuous_fst.prodMk continuous_snd.fst)) continuous_snd.snd)
  have hclosed : IsClosed (Prod.snd '' C) := isClosedMap_snd_of_compactSpace C hC
  have hmem : (p,p) ∈ (Prod.snd '' C)ᶜ := by
    rintro ⟨⟨g,z⟩,hg,rfl⟩
    exact hg.1 (h g hg.2)
  filter_upwards [hclosed.isOpen_compl.eventually_mem hmem] with z hz
  intro g hg
  by_contra hn
  exact hz ⟨(g,z),⟨hn,hg⟩,rfl⟩

/-- Within a small ball any element carrying one point of the slice to
another already belongs to the centre's stabiliser. -/
theorem slice_returns [CompactSpace G] (B : E →L[ℝ] A)
    (hb : ∀ g ∈ R.stabiliser p, ∀ x, B (R.act g x) = B x)
    (u : E → A) (hu : ∀ᶠ z : A × E in 𝓝 (0,p),
      B (R.act (R.exp z.1) z.2) = B p → u z.2 = z.1) :
    ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V, B x = B p → B y = B p →
      ∀ g, R.act g x = y → g ∈ R.stabiliser p := by
  obtain ⟨D,hD,N,hN,hDN⟩ := mem_nhds_prod_iff.mp hu
  have hn : ∀ᶠ g in 𝓝 (1 : G), R.log g ∈ D ∧ R.exp (R.log g) = g :=
    (R.log_cont.eventually (by rw [R.log_one]; exact hD : ∀ᶠ v in 𝓝 (R.log 1), v ∈ D)).and R.exp_log
  obtain ⟨U,hU,ho,h1⟩ := mem_nhds_iff.mp hn
  let O := ⋃ k : R.stabiliser p, (fun g => k.val⁻¹ * g) ⁻¹' U
  have hO : IsOpen O := isOpen_iUnion fun k => ho.preimage (continuous_const.mul continuous_id)
  have hstab : ∀ k ∈ R.stabiliser p, k ∈ O := fun k hk =>
    mem_iUnion.mpr ⟨⟨k,hk⟩,show k⁻¹*k ∈ U by rw [inv_mul_cancel]; exact h1⟩
  obtain ⟨X,hX,Y,hY,hXY⟩ := mem_nhds_prod_iff.mp (R.near_stabiliser p hO hstab)
  refine ⟨N ∩ X ∩ Y,inter_mem (inter_mem hN hX) hY,?_⟩
  intro x hx y hy hxb hyb g he
  obtain ⟨k,hk⟩ := mem_iUnion.mp (show g ∈ O from hXY
    (show (x,y) ∈ X ×ˢ Y from ⟨hx.1.2,hy.2⟩) g he)
  have hh : R.log (k.val⁻¹ * g) ∈ D ∧ R.exp (R.log (k.val⁻¹ * g)) = k.val⁻¹ * g := hU hk
  have hu' (v : A) (hv : v ∈ D) : B (R.act (R.exp v) x) = B p → u x = v :=
    hDN (show (v,x) ∈ D ×ˢ N from ⟨hv,hx.1.1⟩)
  have h0 := hu' 0 (mem_of_mem_nhds hD) (by rw [R.exp_zero,R.one,hxb])
  have hlog := hu' _ hh.1 (by
    rw [hh.2,R.mul,he,hb _ ((R.stabiliser p).inv_mem k.property),hyb])
  have heq := hh.2.symm.trans (by rw [← hlog,h0,R.exp_zero])
  exact (show g = k.val from inv_mul_eq_one.mp heq |>.symm).symm ▸ k.property

end SliceAction

end Cutting.Degeneration.Transport

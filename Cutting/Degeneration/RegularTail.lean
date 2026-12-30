module

public import Cutting.Degeneration.PositiveFlow
public import Cutting.Degeneration.RegularLocus
public import Cutting.Degeneration.FlatChords
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Uniform convergence over all regular balances

Choose the trajectory already constructed over each regular balance.
Every restriction is the old transport by uniqueness. Its visible
parameter is t rather than elapsed time 1−t. The rate of convergence
will be uniform even as the initial balance approaches a wall.
-/

@[expose] public noncomputable section

open Filter Topology Set
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {c : ι → ℂ}
variable (hL : Function.Injective L) (d : ℝ)

include hL in
theorem regular_curve_exists (x : regularLocus L d 1) :
    ∃ f : ℝ → Ambient ι κ, f 1 = x.val ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      FieldTransport L (balance x.val) (1-t) x.val (f t) ∧
      HasDerivAt f (-(familyField L (f t))) t := by
  let a : levelAt L (balance x.val) d 1 := ⟨x.val,x.property.1⟩
  obtain ⟨D,p,ho,hc,h₀,h₁,hm,hd,he,_⟩ := regularEndpoint_spec hL x.property.2 a
  refine ⟨fun t => writeChart L (balance x.val) (p (1-t)), ?_, fun t ht => ?_⟩
  · simpa only [sub_self] using he
  have hu : 1-t ∈ D := hc.ordConnected.out h₀ h₁ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact ⟨⟨D,p,ho,hc,h₀,hu,hm,hd,he,rfl⟩,
    (gradient_curve_deriv hL (balance x.val) (hm hu) (hd _ hu)).comp_const_sub 1 t⟩

def regularPaths (t : ℝ) (x : regularLocus L d 1) : Ambient ι κ :=
  (regular_curve_exists hL d x).choose t

theorem regularPaths_one (x : regularLocus L d 1) :
    regularPaths hL d 1 x = x.val :=
  (regular_curve_exists hL d x).choose_spec.1

theorem regularPaths_move (x : regularLocus L d 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    regularPaths hL d t x = (moveRegular hL d (s := 1) ⟨zero_le_one,le_rfl⟩ ht x).val :=
  ((regular_curve_exists hL d x).choose_spec.2 t ht).1.unique hL
    (moveRegular_spec hL d ⟨zero_le_one,le_rfl⟩ ht x).1

theorem regularPaths_continuous (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Continuous (regularPaths hL d t) := by
  have he : regularPaths hL d t =
      Subtype.val ∘ moveRegular hL d (s := 1) ⟨zero_le_one,le_rfl⟩ ht :=
    funext fun x => regularPaths_move hL d x t ht
  rw [he]
  exact continuous_subtypeVal.comp (moveRegular_continuous hL d _ _)

theorem regularPaths_positive : PositiveFlow L d (regularPaths hL d) where
  initial x := by rw [regularPaths_one]; exact x.property.1.1.2.2
  mem x t ht := by
    rw [regularPaths_move hL d x t (Ioc_subset_Icc_self ht)]
    exact (moveRegular hL d (s := 1) ⟨zero_le_one,le_rfl⟩
      (Ioc_subset_Icc_self ht) x).property.1.1.1
  parameter x t ht := by
    rw [regularPaths_move hL d x t (Ioc_subset_Icc_self ht)]
    exact (moveRegular hL d (s := 1) ⟨zero_le_one,le_rfl⟩
      (Ioc_subset_Icc_self ht) x).property.1.2
  derivative x t ht := ((regular_curve_exists hL d x).choose_spec.2 t (Ioc_subset_Icc_self ht)).2

theorem regularPaths_endpoint : endpoint (regularPaths hL d) = regularPaths hL d 0 := by
  funext x
  have hd := ((regular_curve_exists hL d x).choose_spec.2 0 ⟨le_rfl,zero_le_one⟩).2
  exact (hd.continuousAt.continuousWithinAt (s := Ioi 0)).tendsto.limUnder_eq

theorem regularPaths_extend (x : regularLocus L d 1) (t : ℝ) :
    extendFlow (regularPaths hL d) (t,x) = regularPaths hL d t x := by
  by_cases ht : t = 0
  · rw [ht,extendFlow_zero,regularPaths_endpoint]
  · simp [extendFlow,ht]

variable (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
include haxis hc

/-- One rate for the entire regular locus, and a bound on the actual
length of every trajectory down to its endpoint. -/
theorem regularPaths_square_root :
    ∃ R : GradientRate, R.γ = 1/2 ∧ SpeedBound (regularPaths hL d) R (1/2) ∧
      ∀ x t, t ≤ 1/2 →
        flatVariation (fun u => regularPaths hL d u x) (Icc 0 t) ≤ ENNReal.ofReal (R.radius t) := by
  obtain ⟨R,hγ,hb⟩ := (regularPaths_positive hL d).square_root hL haxis hc
  refine ⟨R,hγ,hb, fun x t ht => ?_⟩
  simpa only [regularPaths_extend] using hb.flat_variation x ht

theorem regularPaths_uniform :
    TendstoUniformly (regularPaths hL d)
      (fun x => (moveRegular hL d (s := 1) (r := 0)
        ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ x).val) (𝓝[>] (0 : ℝ)) := by
  obtain ⟨R,_,hb⟩ := (regularPaths_positive hL d).square_root hL haxis hc
  have hu := hb.control.uniform
  rw [regularPaths_endpoint] at hu
  have he := funext fun x => regularPaths_move hL d x 0 ⟨le_rfl,zero_le_one⟩
  rw [he] at hu
  exact hu

end Cutting.Degeneration.Transport

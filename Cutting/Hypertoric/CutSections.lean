module

public import Cutting.Hypertoric.CutPullback
public import Cutting.Hypertoric.ProductExtension
public import Mathlib.Algebra.CharZero.Infinite

/-!
# Sections of the cut line in the quotient presentation

A section is a regular function on the joint open satisfying both character
equations. On the whole cylinder these equations recover the fixed sections
of Lemma 5.5. Restriction preserves the equations.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Polynomial Multiplicative PrimeSpectrum

variable {ι K Y ρ : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ) (d : ℕ)

local notation "J" => momentIdeal g
local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)
local notation "U" => semistableOpen (momentIdeal g) iota lam
local notation "T" => Regular (cylinder (semistableOpen (momentIdeal g) iota lam))
local notation "S" => CutRegular (momentIdeal g) iota lam d
local notation "W" => jointSpace (momentIdeal g) iota lam d
local notation "res" => cutRestrict (momentIdeal g) iota lam d
local notation "toProd" => productPolynomial (momentIdeal g) iota lam
local notation "toCut" => cutPolynomial (momentIdeal g) iota lam d

def reducingCutPull (t : Multiplicative Y →* Kˣ) : S →ₐ[K] S :=
  cutPull J iota lam d (torusPull J iota t) (torus_scales J iota t) 1

def diagonalCutPull (c : Kˣ) : S →ₐ[K] S :=
  cutPull J iota lam d (rotationPull g c) (rotation_scales g c) c

local notation "red" => fun t => AlgHom.toRingHom (reducingCutPull g iota lam d t)
local notation "diag" => fun c => AlgHom.toRingHom (diagonalCutPull g iota lam d c)
local notation "redProd" => fun t => AlgHom.toRingHom (reducingProductPull (momentIdeal g) iota lam t)
local notation "diagProd" => fun c => AlgHom.toRingHom (diagonalPull g iota lam c)

/-- Descent data for the nth tensor power of the character line on the cut.
We use the presentation by the joint semistable open and the two tori. -/
def cutSections (n : ℕ) : Submodule K S where
  carrier := {s | JointEigen (red) (diag) (iota lam) d n s}
  zero_mem' := ⟨fun _ => by rw [map_zero, smul_zero], fun _ => by rw [map_zero, smul_zero]⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨fun t => by rw [map_add, ha.1 t, hb.1 t, smul_add],
      fun c => by rw [map_add, ha.2 c, hb.2 c, smul_add]⟩
  smul_mem' := by
    intro a s hs
    constructor
    · intro t
      change reducingCutPull g iota lam d t (a • s) = _
      rw [map_smul, show reducingCutPull g iota lam d t s = _ from hs.1 t, smul_comm]
    · intro c
      change diagonalCutPull g iota lam d c (a • s) = _
      rw [map_smul, show diagonalCutPull g iota lam d c s = _ from hs.2 c, smul_comm]

theorem mem_cutSections (n : ℕ) (s : S) :
    s ∈ cutSections g iota lam d n ↔ JointEigen (red) (diag) (iota lam) d n s := Iff.rfl

theorem mem_product_joint (n : ℕ) (s : T) :
    s ∈ invariantSections g iota lam n (n*d) ↔
      JointEigen (redProd) (diagProd) (iota lam) d n s := by
  refine and_congr_right fun _ => forall_congr' fun c => ?_
  change ((c : K) ^ (-((n*d : ℕ) : ℤ))) • diagonalPull g iota lam c s = s ↔
    diagonalPull g iota lam c s = (c : K)^(n*d) • s
  rw [zpow_neg, zpow_natCast, inv_smul_eq_iff₀ (pow_ne_zero _ c.ne_zero)]

theorem cutRestrict_mem (n : ℕ) {s : T} (hs : s ∈ invariantSections g iota lam n (n*d)) :
    res s ∈ cutSections g iota lam d n := by
  rw [mem_product_joint] at hs
  constructor
  · intro t
    exact (cutPull_restrict J iota lam d _ (torus_scales J iota t) 1 s).trans
      ((congrArg (res) (hs.1 t)).trans (map_smul (res) _ _))
  · intro c
    exact (cutPull_restrict J iota lam d _ (rotation_scales g c) c s).trans
      ((congrArg (res) (hs.2 c)).trans (map_smul (res) _ _))

variable [CharZero K] [(extendedIdeal (momentIdeal g)).IsPrime]

omit [CharZero K] in
theorem productPolynomial_injective : Function.Injective (toProd) :=
  Regular.injective (C_ne_zero.mpr (chartMonomial_ne_zero J lam))
    (basicOpen_C_le_cylinder U (chart_le J iota lam (positiveChart_lift iota lam)))

theorem mem_invariantSections_polynomial (hsep : SeparatesWeights K Y) (n : ℕ) (p : (Q)[X]) :
    toProd p ∈ invariantSections g iota lam n (n*d) ↔ p ∈ W n := by
  rw [mem_product_joint, mem_jointSpace_iff g iota lam d n hsep]
  exact jointEigen_map_iff (toProd) (productPolynomial_injective g iota lam)
    (fun t => productPull_base J iota lam _ (torus_scales J iota t) 1)
    (fun c => productPull_base J iota lam _ (rotation_scales g c) c) p

omit [(extendedIdeal (momentIdeal g)).IsPrime] in
theorem mem_cutSections_polynomial (hsep : SeparatesWeights K Y)
    (hinj : Function.Injective (toCut)) (n : ℕ) (p : (Q)[X]) :
    toCut p ∈ cutSections g iota lam d n ↔ p ∈ W n := by
  rw [mem_cutSections, mem_jointSpace_iff g iota lam d n hsep]
  exact jointEigen_map_iff (toCut) hinj
    (fun t => cutPull_base J iota lam d _ (torus_scales J iota t) 1)
    (fun c => cutPull_base J iota lam d _ (rotation_scales g c) c) p

theorem exists_joint_polynomial (hsep : SeparatesWeights K Y)
    (n : ℕ) {s : T} (hs : s ∈ invariantSections g iota lam n (n*d)) :
    ∃ p ∈ W n, toProd p = s := by
  obtain ⟨p, hp⟩ := extend_productSection J iota lam hsep n hs.1
  refine ⟨p, (mem_invariantSections_polynomial g iota lam d hsep n p).mp ?_, hp⟩
  exact (show toProd p = s from hp).symm ▸ hs

end Cutting.Hypertoric

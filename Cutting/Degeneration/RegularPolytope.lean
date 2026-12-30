module

public import Cutting.Degeneration.CommonMoments
public import Cutting.Degeneration.PolytopeDilation
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The regular part of the polytope of Theorem 2.1

To compare the moment image with the character calculation, impose
the affine balance equations and order the retained coordinates with
the auxiliary coordinate first. We keep the residual point as part of
the input, so this comparison needs no choice of a left inverse of U.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι σ : Type} [Fintype ι] {n : ℕ}
variable (L : Axis (Fin n) →L[ℂ] (ι → ℂ))
variable (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ) (d : ℕ)

def affineRegular :=
  {a : (σ → ℝ) × regularLocus L (d : ℝ) 1 |
    balance a.2.val = fun i => U a.1 i + (lam i : ℝ)}

variable {L} (hL : Function.Injective L)

def affineMoments (a : affineRegular L U lam d) : (σ → ℝ) × (Fin (n+1) → ℝ) :=
  (a.val.1, fun j => (commonMoments hL (d : ℝ) a.val.2).2 (finSuccEquiv n j))

theorem affineMoments_continuous :
    Continuous (affineMoments U lam d hL) := by
  have hs : Continuous (fun a : affineRegular L U lam d => a.val.2) :=
    continuous_snd.comp continuous_subtypeVal
  have hm := ((commonMoments_continuous hL (d : ℝ)).comp hs).snd
  exact (continuous_fst.comp continuous_subtypeVal).prodMk
    (continuous_pi fun j => (continuous_apply (finSuccEquiv n j)).comp hm)

private theorem simplex_iff_polytope (x : σ → ℝ) (m : Option (Fin n) → ℝ) :
    m ∈ momentSimplex _ ((d : ℝ) - realSlack (fun i => U x i + (lam i : ℝ))) ↔
      (x, fun j => m (finSuccEquiv n j)) ∈ cutPolytope U lam d (n+1) := by
  simp only [momentSimplex, cutPolytope, Set.mem_ofPred_eq, le_sub_iff_add_le',
    Equiv.sum_comp]
  exact and_congr (finSuccEquiv n).surjective.forall Iff.rfl

variable [Nonempty ι] {c : ι → ℂ}

/-- The exact regular slice of the same polytope that indexes the
Veronese weights. Only the residual balance has to be regular. -/
theorem affineMoments_range (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) :
    Set.range (affineMoments U lam d hL) =
      {p ∈ cutPolytope U lam d (n+1) | RegularLevel (fun i => U p.1 i + (lam i : ℝ)) (d : ℝ)} := by
  have hr := commonMoments_range hL (d : ℝ) haxis hc
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    have hx : commonMoments hL (d : ℝ) a.val.2 ∈ Set.range (commonMoments hL (d : ℝ)) :=
      ⟨_, rfl⟩
    rw [hr] at hx
    have he : (commonMoments hL (d : ℝ) a.val.2).1 =
        fun i => U a.val.1 i + (lam i : ℝ) := a.property
    simp only [Set.mem_ofPred_eq, he] at hx
    exact ⟨(simplex_iff_polytope U lam d a.val.1 _).mp hx.2, hx.1⟩
  · rintro ⟨hp,hreg⟩
    let m := fun j => p.2 ((finSuccEquiv n).symm j)
    have hm : (fun j => m (finSuccEquiv n j)) = p.2 := by
      funext j
      simp [m]
    have hx : ((fun i => U p.1 i + (lam i : ℝ)), m) ∈ Set.range (commonMoments hL (d : ℝ)) := by
      rw [hr]
      refine ⟨hreg, (simplex_iff_polytope U lam d p.1 m).mpr ?_⟩
      rw [hm]
      exact hp
    obtain ⟨a,ha⟩ := hx
    refine ⟨⟨(p.1,a),congrArg Prod.fst ha⟩, Prod.ext rfl ?_⟩
    change (fun j => (commonMoments hL (d : ℝ) a).2 (finSuccEquiv n j)) = p.2
    rw [ha]
    exact hm

/-- At a regular residual point, membership of the rescaled character
in the moment image is equivalent to occurrence in the Veronese. -/
theorem veroneseWeight_iff_regular_image (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
    {M : Type} [AddCommGroup M] (B : M →+ (ι → ℤ))
    (lift : M → σ → ℝ) (hU : ∀ x i, U (lift x) i = (B x i : ℝ))
    (K : Type) [CommRing K] [Nontrivial K] (N : ℕ) (hN : 0 < N)
    (m : ℕ) (hm : 0 < m) (v : torusLattice M (n+1))
    (hx : RegularLevel (fun i => U ((↑(m*N) : ℝ)⁻¹ • lift v.1) i + (lam i : ℝ)) (d : ℝ)) :
    veroneseWeight B lam d (n+1) K N hN m v ↔
      ((↑(m*N) : ℝ)⁻¹ • lift v.1, fun j => (v.2 j : ℝ) / ↑(m*N)) ∈
        Set.range (affineMoments U lam d hL) := by
  rw [affineMoments_range U lam d hL haxis hc,
    veroneseWeight_iff_cutPolytope B lam d (n+1) K N hN m v lift U hU hm]
  exact (and_iff_left hx).symm

end Cutting.Degeneration.Transport

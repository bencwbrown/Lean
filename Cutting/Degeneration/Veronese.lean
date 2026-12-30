module

public import Cutting.Degeneration.Scaled

/-!
# The intrinsic Veronese grading

The subalgebra is the internal sum of the pieces of degree mN. In this
subalgebra they receive degree m. Positivity of N ensures that distinct
new degrees still pick out distinct homogeneous pieces in the original
algebra, and its inclusion is bijective on corresponding pieces.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] (N : ℕ)

/-- A family of homogeneous submodules of the original algebra. -/
def veronesePiece (m : ℕ) : Submodule R B := ℬ (m * N)

instance veronesePiece_monoid : SetLike.GradedMonoid (veronesePiece ℬ N) where
  one_mem := by simpa [veronesePiece] using SetLike.one_mem_graded ℬ
  mul_mem := by
    intro i j x y hx hy
    rw [veronesePiece, add_mul]
    exact SetLike.mul_mem_graded (show x ∈ ℬ (i * N) from hx) (show y ∈ ℬ (j * N) from hy)

/-- The sum of the pieces indexed by multiples of N, inside B. -/
def veronese : Subalgebra R B := (DirectSum.coeAlgHom (veronesePiece ℬ N)).range

theorem veronese_toSubmodule :
    (veronese ℬ N).toSubmodule = ⨆ m : ℕ, ℬ (m * N) :=
  (Submodule.iSup_eq_toSubmodule_range (veronesePiece ℬ N)).symm

theorem mem_veronese {m : ℕ} {b : B} (hb : b ∈ ℬ (m * N)) : b ∈ veronese ℬ N := by
  change b ∈ (veronese ℬ N).toSubmodule
  rw [veronese_toSubmodule]
  exact Submodule.mem_iSup_of_mem m hb

theorem veronese_le_adjoin (s : Finset B)
    (hs : ∀ m : ℕ, ∀ x ∈ ℬ (m * N), x ∈ Algebra.adjoin R (s : Set B)) :
    veronese ℬ N ≤ Algebra.adjoin R (s : Set B) := by
  change (veronese ℬ N).toSubmodule ≤ (Algebra.adjoin R (s : Set B)).toSubmodule
  rw [veronese_toSubmodule]
  exact iSup_le fun m => fun x hx => hs m x hx

/-- Regrade the subalgebra so that degree N becomes degree one. -/
def veroneseGrade (_hN : 0 < N) (m : ℕ) : Submodule R (veronese ℬ N) :=
  (ℬ (m * N)).comap (veronese ℬ N).val.toLinearMap

variable (hN : 0 < N)

theorem mem_veroneseGrade (m : ℕ) (x : veronese ℬ N) :
    x ∈ veroneseGrade ℬ N hN m ↔ x.val ∈ ℬ (m * N) := Iff.rfl

instance veroneseGrade_monoid : SetLike.GradedMonoid (veroneseGrade ℬ N hN) where
  one_mem := by
    rw [mem_veroneseGrade, zero_mul]
    exact SetLike.one_mem_graded ℬ
  mul_mem := by
    intro i j x y hx hy
    rw [mem_veroneseGrade, add_mul]
    exact SetLike.mul_mem_graded ((mem_veroneseGrade ℬ N hN i x).mp hx)
      ((mem_veroneseGrade ℬ N hN j y).mp hy)

theorem veroneseGrade_independent : iSupIndep (veroneseGrade ℬ N hN) := by
  have hi : iSupIndep (fun i : ℕ => ℬ (i * N)) :=
    (DirectSum.Decomposition.isInternal ℬ).submodule_iSupIndep.comp
      (f := fun i : ℕ => i * N) (fun _ _ h => Nat.eq_of_mul_eq_mul_right hN h)
  intro i
  let U := ⨆ (j : ℕ) (_ : j ≠ i), ℬ (j * N)
  have h : (⨆ (j : ℕ) (_ : j ≠ i), veroneseGrade ℬ N hN j) ≤
      U.comap (veronese ℬ N).val.toLinearMap := by
    exact iSup₂_le fun j hj =>
      Submodule.comap_mono (le_iSup₂ (f := fun j (_ : j ≠ i) => ℬ (j * N)) j hj)
  apply Submodule.disjoint_def.mpr
  intro x hx hx'
  exact Subtype.ext (Submodule.disjoint_def.mp (hi i) x.val (show x.val ∈ ℬ (i * N) from hx)
    (show x.val ∈ U from h hx'))

theorem veroneseGrade_iSup : iSup (veroneseGrade ℬ N hN) = ⊤ := by
  let U := iSup (veroneseGrade ℬ N hN)
  have h : (veronese ℬ N).toSubmodule ≤ U.map (veronese ℬ N).val.toLinearMap := by
    rw [veronese_toSubmodule]
    refine iSup_le fun m => ?_
    intro x hx
    let y : veronese ℬ N := ⟨x, mem_veronese ℬ N hx⟩
    have hy : y ∈ veroneseGrade ℬ N hN m := hx
    exact ⟨y, Submodule.mem_iSup_of_mem m hy, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := h (show x.val ∈ (veronese ℬ N).toSubmodule from x.property)
  exact (show y = x from Subtype.ext he) ▸ hy

instance veroneseGradedAlgebra : GradedAlgebra (veroneseGrade ℬ N hN) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (veroneseGrade_independent ℬ N hN) (veroneseGrade_iSup ℬ N hN)).gradedAlgebra

/-- The inclusion preserves homogeneous components after multiplying degrees by N. -/
def veroneseScaled : Scaled (R := R) (A := ↥(veronese ℬ N)) (B := B)
    (veroneseGrade ℬ N hN) ℬ N where
  hom := (veronese ℬ N).val
  pos := hN
  mem := fun {_ _} hx => hx
  onto := fun _ b hb => ⟨⟨b, mem_veronese ℬ N hb⟩, hb, rfl⟩

theorem veroneseScaled_injective : Function.Injective (veroneseScaled ℬ N hN).hom :=
  fun _ _ h => Subtype.ext h

/-- A finite family of homogeneous generators of the multiple-degree pieces
lifts to degree-one generators of the regraded algebra. -/
theorem veronese_generated_in_one (s : Finset B)
    (hdeg : ∀ x ∈ s, x ∈ ℬ N)
    (hs : ∀ m : ℕ, ∀ x ∈ ℬ (m * N), x ∈ Algebra.adjoin R (s : Set B)) :
    ∃ t : Finset (veronese ℬ N), (∀ x ∈ t, x ∈ veroneseGrade ℬ N hN 1) ∧
      Algebra.adjoin R (t : Set (veronese ℬ N)) = ⊤ := by
  classical
  let lift : s → veronese ℬ N := fun x =>
    ⟨x.val, mem_veronese ℬ N (m := 1) (by simpa only [one_mul] using hdeg x x.property)⟩
  let t := s.attach.image lift
  refine ⟨t, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_veroneseGrade, one_mul]
    exact hdeg _ x.property
  · let f := (veronese ℬ N).val
    have him : (s : Set B) ⊆ f '' (t : Set (veronese ℬ N)) := by
      intro x hx
      let z : s := ⟨x, hx⟩
      exact ⟨lift z, Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _, rfl⟩, rfl⟩
    have hle : veronese ℬ N ≤ (Algebra.adjoin R (t : Set (veronese ℬ N))).map f := by
      rw [AlgHom.map_adjoin]
      exact (veronese_le_adjoin ℬ N s hs).trans (Algebra.adjoin_mono him)
    apply top_unique
    intro x _
    obtain ⟨y, hy, h⟩ := Subalgebra.mem_map.mp (hle x.property)
    exact (show y = x from Subtype.ext h) ▸ hy

end Cutting.Degeneration

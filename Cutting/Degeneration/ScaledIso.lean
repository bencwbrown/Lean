module

public import Cutting.Degeneration.ProjGluing
public import Cutting.Degeneration.ScaledAway

/-!
# Proj is invariant under passing to a Veronese

For a graded inclusion which is bijective from A(m) to B(mN), the standard
opens at the images cover Proj B. Indeed, the N-th power of each
positive homogeneous b is in the image and defines the same open as b.
The degree-zero localisations on corresponding opens are isomorphic.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace Cutting.Degeneration.Scaled

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {N : ℕ} (F : Scaled 𝒜 ℬ N)

abbrev Index (𝒜 : ℕ → Submodule R A) := Σ m : PNat, 𝒜 m.val

def times (i j : Index 𝒜) : Index 𝒜 :=
  ⟨⟨i.1.val + j.1.val, Nat.add_pos_left i.1.property _⟩,
    ⟨i.2.val * j.2.val, SetLike.mul_mem_graded i.2.property j.2.property⟩⟩

abbrev allCharts (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] : ProjCharts 𝒜 (Index 𝒜) times where
  elem i := i.2.val
  deg i := i.1.val
  mem i := i.2.property
  pos i := i.1.property
  prod _ _ := rfl
  covers x := by
    let i : Index 𝒜 := (Proj.affineOpenCover 𝒜).idx x
    have h := (Proj.affineOpenCover 𝒜).covers x
    refine ⟨i, ?_⟩
    rw [← Proj.opensRange_awayι 𝒜 i.2.val i.2.property i.1.property]
    exact h

abbrev imageCharts : ProjCharts ℬ (Index 𝒜) times where
  elem i := F.hom i.2.val
  deg i := i.1.val * N
  mem i := F.mem i.2.property
  pos i := Nat.mul_pos i.1.property F.pos
  prod i j := map_mul F.hom i.2.val j.2.val
  covers x := by
    obtain ⟨i, hi⟩ := (allCharts ℬ).covers x
    have hp : i.2.val ^ N ∈ ℬ (i.1.val * N) := by
      rw [Nat.mul_comm]
      exact SetLike.pow_mem_graded N i.2.property
    obtain ⟨a, ha, he⟩ := F.onto _ _ hp
    refine ⟨⟨i.1, ⟨a, ha⟩⟩, ?_⟩
    change x ∈ Proj.basicOpen ℬ (F.hom a)
    rw [he, Proj.basicOpen_pow ℬ _ N F.pos]
    exact hi

variable (hi : Function.Injective F.hom)

def chartIso (hi : Function.Injective F.hom) (i : Index 𝒜) :
    F.imageCharts.chart i ≅ (allCharts 𝒜).chart i :=
  let e := RingEquiv.ofBijective (F.away i.2.val)
    ⟨F.away_injective i.2.property hi, F.away_surjective i.2.property⟩
  Scheme.Spec.mapIso e.toCommRingCatIso.op

theorem chartIso_hom (i : Index 𝒜) :
    (F.chartIso hi i).hom = Spec.map (CommRingCat.ofHom (F.away i.2.val)) := rfl

theorem chartIso_left (i j : Index 𝒜) :
    F.imageCharts.left i j ≫ (F.chartIso hi i).hom =
      (F.chartIso hi (times i j)).hom ≫ (allCharts 𝒜).left i j := by
  rw [chartIso_hom, chartIso_hom, ProjCharts.left, ProjCharts.left, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext z : 2
  exact (F.away_compat i.2.property j.2.property rfl z).symm

theorem chartIso_right (i j : Index 𝒜) :
    F.imageCharts.right i j ≫ (F.chartIso hi j).hom =
      (F.chartIso hi (times i j)).hom ≫ (allCharts 𝒜).right i j := by
  rw [chartIso_hom, chartIso_hom, ProjCharts.right, ProjCharts.right, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext z : 2
  exact (F.away_compat j.2.property i.2.property (mul_comm _ _) z).symm

/-- Glue the chart isomorphisms and their inverses. -/
def projIso (hi : Function.Injective F.hom) : Proj ℬ ≅ Proj 𝒜 :=
  (F.imageCharts.glueIso (allCharts 𝒜) (F.chartIso hi) (F.chartIso_left hi) (F.chartIso_right hi)).val

@[reassoc]
theorem projIso_chart (i : Index 𝒜) :
    F.imageCharts.ι i ≫ (F.projIso hi).hom = (F.chartIso hi i).hom ≫ (allCharts 𝒜).ι i :=
  (F.imageCharts.glueIso (allCharts 𝒜) (F.chartIso hi) (F.chartIso_left hi)
    (F.chartIso_right hi)).property i

@[reassoc]
theorem projIso_over : (F.projIso hi).hom ≫ projToBase 𝒜 = projToBase ℬ := by
  apply F.imageCharts.hom_ext
  intro i
  rw [projIso_chart_assoc, chartIso_hom, ProjCharts.ι, ProjCharts.ι,
    awayι_projToBase, awayι_projToBase, ← Spec.map_comp]
  congr 1
  ext r : 2
  exact F.away_scalar i.2.val r

end Cutting.Degeneration.Scaled

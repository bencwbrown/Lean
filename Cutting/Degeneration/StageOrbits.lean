module

public import Mathlib.Topology.Maps.OpenQuotient
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# The topology of each stage of the compact quotient

The projection is open since the saturation of an open set is the
union of its translates. A compact acting group gives a closed orbit
relation and hence a Hausdorff quotient. Neither proof needs freeness.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

open Set Topology TopologicalSpace

variable {G X Q : Type} [Group G] (a : G → X → X)

def stageOrbitSetoid (h1 : ∀ x, a 1 x = x)
    (hm : ∀ g h x, a (g*h) x = a g (a h x)) : Setoid X where
  r x y := ∃ g, a g x = y
  iseqv := by
    constructor
    · exact fun x => ⟨1,h1 x⟩
    · rintro x _ ⟨g,rfl⟩
      exact ⟨g⁻¹,by rw [← hm, inv_mul_cancel, h1]⟩
    · rintro x _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
      exact ⟨h*g,hm h g x⟩

variable [TopologicalSpace X] [TopologicalSpace Q]

omit [Group G] in
theorem stageOrbit_open (π : X → Q) (hq : IsQuotientMap π)
    (he : ∀ x y, π x = π y ↔ ∃ g, a g x = y)
    (hc : ∀ g, Continuous (a g)) :
    IsOpenQuotientMap π := by
  refine .of_isOpenMap_isQuotientMap ?_ hq
  intro S hs
  apply hq.isCoinducing.isOpen_preimage.mp
  have h : π ⁻¹' (π '' S) = ⋃ g, a g ⁻¹' S := by
    ext x
    simp only [mem_preimage,mem_image,mem_iUnion]
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨g,hg⟩ := (he x y).mp hxy.symm
      exact ⟨g,hg.symm ▸ hy⟩
    · rintro ⟨g,hg⟩
      exact ⟨_,hg,((he x _).mpr ⟨g,rfl⟩).symm⟩
  rw [h]
  exact isOpen_iUnion fun g => hs.preimage (hc g)

omit [Group G] in
theorem stageOrbit_t2 [TopologicalSpace G] [CompactSpace G] [T2Space X]
    (π : X → Q) (ho : IsOpenQuotientMap π)
    (he : ∀ x y, π x = π y ↔ ∃ g, a g x = y)
    (hc : Continuous (fun z : G × X => a z.1 z.2)) :
    T2Space Q := by
  let S := {z : G × X × X | a z.1 z.2.1 = z.2.2}
  have hS : IsClosed S := isClosed_eq
    (hc.comp (continuous_fst.prodMk continuous_snd.fst)) continuous_snd.snd
  rw [t2_iff_isClosed_diagonal, ← (ho.prodMap ho).isQuotientMap.isClosed_preimage]
  have h : Prod.map π π ⁻¹' diagonal Q = Prod.snd '' S := by
    ext ⟨x,y⟩
    change π x = π y ↔ _
    rw [he]
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨(g,x,y),hg,rfl⟩
    · rintro ⟨⟨g,u,v⟩,hg,hxy⟩
      change (u,v) = (x,y) at hxy
      cases hxy
      exact ⟨g,hg⟩
  rw [h]
  exact isClosedMap_snd_of_compactSpace S hS

end Cutting.Degeneration.Transport

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A local representative for a quotient

The normalisation is defined on an ambient open set. On the level
it chooses a point in the same orbit and has the same value on
equivalent points. Its fixed locus will serve as a local slice.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {π : S → Q} {a : S}

/-- A smooth choice of representatives with an ambient extension into the level. -/
structure OrbitRetraction (π : S → Q) (a : S) (r : E → E) (O : Set E) : Prop where
  openSet : IsOpen O
  base : a.val ∈ O
  fixed : r a.val = a.val
  smooth : ContDiffOn ℝ ∞ r O
  lands : MapsTo r O S
  orbit : ∀ (p : S) (hp : p.val ∈ O), π ⟨r p.val,lands hp⟩ = π p
  idempotent : ∀ᶠ y in 𝓝 a.val, r (r y) = r y
  unique : ∀ p q : S, p.val ∈ O → q.val ∈ O → π p = π q → r p.val = r q.val

namespace OrbitRetraction

theorem compose {s N : E → E} {V : Set E}
    (hs : s a.val = a.val)
    (hd : ∀ᶠ p in 𝓝 a.val, ContDiffAt ℝ ∞ s p ∧ s p ∈ S ∧ (p ∈ S → s p = p))
    (hV : IsOpen V) (ha : a.val ∈ V) (hN : ContDiffOn ℝ ∞ N V) (hn : N a.val = a.val)
    (ho : ∀ p : S, p.val ∈ V → ∃ q : S, q.val = N p.val ∧ π q = π p)
    (hu : ∀ p q : S, p.val ∈ V → q.val ∈ V → π p = π q → N p.val = N q.val) :
    ∃ O, OrbitRetraction π a (N ∘ s) O := by
  have hc := hd.self_of_nhds.1.continuousAt
  have he := hd.and (hc.eventually (hV.eventually_mem (show s a.val ∈ V by rwa [hs])))
  obtain ⟨O,hO,hopen,hbase⟩ := mem_nhds_iff.mp he
  have hmem : MapsTo (N ∘ s) O S := by
    intro y hy
    obtain ⟨q,hq,_⟩ := ho ⟨_,(hO hy).1.2.1⟩ (hO hy).2
    exact (show N (s y) ∈ S from (show q.val = N (s y) from hq) ▸ q.property)
  have heq (p : S) (h : p.val ∈ O) :
      (N ∘ s) p.val = N p.val ∧ p.val ∈ V := by
    have hie := (hO h).1.2.2 p.property
    exact ⟨congrArg N hie,hie ▸ (hO h).2⟩
  refine ⟨O,hopen,hbase,by rw [Function.comp_apply,hs,hn],?_,hmem,?_,?_,?_⟩
  · intro y hy
    exact ((hN.contDiffAt (hV.mem_nhds (hO hy).2)).comp y (hO hy).1.1).contDiffWithinAt
  · intro p hp
    obtain ⟨q,hq,hπ⟩ := ho p (heq p hp).2
    exact (congrArg π (Subtype.ext ((heq p hp).1.trans hq.symm))).trans hπ
  · have hns : ContinuousAt (N ∘ s) a.val :=
      (hN.continuousOn.continuousAt (hV.mem_nhds (show s a.val ∈ V by rwa [hs]))).comp hc
    have h₀ : (N ∘ s) a.val ∈ O := by rwa [Function.comp_apply,hs,hn]
    filter_upwards [hopen.mem_nhds hbase, hns.eventually (hopen.eventually_mem h₀)] with y hy hy'
    let p : S := ⟨s y,(hO hy).1.2.1⟩
    obtain ⟨q,hq,hπ⟩ := ho p (hO hy).2
    have hqO : q.val ∈ O := by rw [hq]; exact hy'
    have hf := hu q p (heq q hqO).2 (hO hy).2 hπ
    exact (congrArg (N ∘ s) hq.symm).trans ((heq q hqO).1.trans hf)
  intro p q hp hq hπ
  exact (heq p hp).1.trans ((hu p q (heq p hp).2 (heq q hq).2 hπ).trans (heq q hq).1.symm)

end OrbitRetraction

end Cutting.Degeneration.Transport
